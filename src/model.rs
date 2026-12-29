//! What a program's data looks like, for the strict checks and the verifier:
//! every item with its type, the tables it is in, what shares its storage,
//! and which statements write it.

use crate::lower::{children, size_of};
use cobfront::ast::*;
use std::collections::{BTreeSet, HashMap, HashSet};

/// A numeric item: values are whole numbers of 10^-scale, from `lo` to `hi`.
#[derive(Debug, Clone, PartialEq)]
pub struct Num {
    pub scale: u32,
    pub lo: i128,
    pub hi: i128,
    /// DISPLAY or packed: its bytes may not be a number at all.
    pub can_be_garbage: bool,
    pub index: bool,
    /// Limits are the storage's (COMP-5), not the PICTURE's.
    pub native: bool,
    /// COMP: any bytes are a number, but maybe one its PICTURE has no room for.
    pub binary: bool,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Ty {
    Num(Num),
    /// Numeric edited: digits before the point, decimals, can show a sign.
    Edited { int: u32, scale: u32, signed: bool },
    Text,
    Group,
    /// Floating point, pointers, P pictures...: values are not modelled.
    Other,
}

#[derive(Debug, Clone)]
pub struct Item {
    pub name: Option<String>,
    pub parent: Option<usize>,
    pub children: Vec<usize>,
    pub ty: Ty,
    /// Bytes of one occurrence.
    pub size: u64,
    /// Tables it is in, outermost first, its own included.
    pub dims: Vec<(u32, Option<Ident>)>,
    pub value: Option<Value>,
    pub pic: String,
    pub file: Option<String>,
    pub linkage: bool,
    pub external: bool,
    /// It, or something it is in, REDEFINES.
    pub redefines: bool,
    pub indexes: Vec<String>,
    /// Storage classes: (redefinition group, which member of it).
    classes: Vec<(usize, usize)>,
}

#[derive(Debug, Clone)]
pub struct CondName {
    pub parent: usize,
    pub values: Vec<CondValue>,
}

#[derive(Debug, Default)]
pub struct Model {
    pub items: Vec<Item>,
    names: HashMap<String, Vec<usize>>,
    conds: HashMap<String, Vec<CondName>>,
    pub constants: HashMap<String, Expr>,
    /// Items (elementary) that share storage with each elementary item.
    pub overlaps: Vec<Vec<usize>>,
    /// Numeric items whose bytes may come from somewhere that doesn't check them.
    pub untrusted: HashSet<usize>,
    pub files: HashMap<String, Vec<usize>>,
    file_status: HashMap<String, Vec<Ident>>,
    /// The FILE STATUS items.
    pub statuses: HashSet<String>,
    class_count: usize,
}

/// How a statement writes an item.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum How {
    /// As its type: a number stays a number.
    Typed,
    /// As bytes, or from outside the program.
    Bytes,
}

pub fn pow10(n: u32) -> i128 {
    10i128.checked_pow(n).unwrap_or(i128::MAX)
}

/// The class of an elementary item.
pub(crate) fn ty_of(it: &DataItem) -> Ty {
    let bits = |bytes: u32, signed: bool| -> (i128, i128) {
        let b = bytes * 8;
        if signed {
            (-(1i128 << (b - 1)), (1i128 << (b - 1)) - 1)
        } else {
            (0, (1i128 << b) - 1)
        }
    };
    let num = |scale: u32, (lo, hi): (i128, i128), garbage: bool, native: bool| {
        Ty::Num(Num { scale, lo, hi, can_be_garbage: garbage, index: false, native, binary: false })
    };
    if let Some(Usage::FixedBinary { word, signed }) = &it.usage {
        let bytes = if word.contains("CHAR") {
            1
        } else if word.contains("SHORT") {
            2
        } else if word.contains("DOUBLE") {
            8
        } else if word.contains("LONG") || word.contains("INT") {
            4
        } else {
            return Ty::Other;
        };
        return num(0, bits(bytes, *signed), false, true);
    }
    if matches!(it.usage, Some(Usage::Index)) {
        return Ty::Num(index_num());
    }
    let Some(p) = &it.picture else { return Ty::Other };
    match p.category {
        PicCategory::Numeric => {
            if p.expanded.contains('P') || p.scale < 0 || p.digits > 36 {
                return Ty::Other;
            }
            let hi = pow10(p.digits) - 1;
            let dec = (if p.signed { -hi } else { 0 }, hi);
            let scale = p.scale as u32;
            match &it.usage {
                None | Some(Usage::Display) => num(scale, dec, true, false),
                Some(Usage::Packed) | Some(Usage::PackedUnsigned) => num(scale, dec, true, false),
                Some(Usage::Binary) if p.digits <= 18 => {
                    Ty::Num(Num { scale, lo: dec.0, hi: dec.1, can_be_garbage: false, index: false, native: false, binary: true })
                }
                Some(Usage::NativeBinary { word }) if p.digits <= 18 && word.ends_with("-5") => {
                    let bytes = match p.digits {
                        0..=2 => 1,
                        3..=4 => 2,
                        5..=9 => 4,
                        _ => 8,
                    };
                    num(scale, bits(bytes, p.signed), false, true)
                }
                _ => Ty::Other,
            }
        }
        PicCategory::NumericEdited => {
            let scale = p.scale.max(0) as u32;
            Ty::Edited {
                int: p.digits.saturating_sub(scale),
                scale,
                signed: ['+', '-', 'C', 'D'].iter().any(|c| p.expanded.contains(*c)),
            }
        }
        PicCategory::Alphabetic | PicCategory::Alphanumeric => Ty::Text,
        _ => Ty::Other,
    }
}

fn index_num() -> Num {
    Num { scale: 0, lo: -(1 << 31), hi: (1 << 31) - 1, can_be_garbage: false, index: true, native: true, binary: false }
}

impl Model {
    fn class(&mut self) -> usize {
        self.class_count += 1;
        self.class_count
    }

    pub fn new(prog: &Program) -> Model {
        let mut m = Model::default();
        let d = &prog.data;
        for f in &prog.environment.files {
            let v: Vec<Ident> = f.file_status.iter().chain(&f.relative_key).cloned().collect();
            m.statuses.extend(f.file_status.iter().map(|s| s.name.clone()));
            m.file_status.insert(f.name.clone(), v);
        }
        for f in &d.files {
            let class = m.class();
            let mut recs = vec![];
            for (k, r) in f.records.iter().enumerate() {
                recs.push(m.add(r, None, Some(&f.name), false, &[(class, k)]));
            }
            m.files.insert(f.name.clone(), recs);
        }
        m.add_list(&d.working_storage, None, false, &[]);
        m.add_list(&d.local_storage, None, false, &[]);
        m.add_list(&d.linkage, None, true, &[]);
        for n in ["RETURN-CODE", "TALLY"] {
            if !m.names.contains_key(n) {
                let id = m.push(Item {
                    name: Some(n.into()),
                    parent: None,
                    children: vec![],
                    ty: Ty::Num(Num { index: false, ..index_num() }),
                    size: 4,
                    dims: vec![],
                    value: Some(Value::Figurative { fig: Figurative::Zero, all: false }),
                    pic: String::new(),
                    file: None,
                    linkage: false,
                    external: false,
                    redefines: false,
                    indexes: vec![],
                    classes: vec![],
                });
                m.names.insert(n.into(), vec![id]);
            }
        }
        m.overlaps = (0..m.items.len())
            .map(|a| {
                if m.items[a].classes.is_empty() {
                    return vec![];
                }
                (0..m.items.len())
                    .filter(|&b| {
                        m.items[b].children.is_empty()
                            && m.items[a].classes.iter().any(|(c, k)| {
                                m.items[b].classes.iter().any(|(c2, k2)| c == c2 && k != k2)
                            })
                    })
                    .collect()
            })
            .collect();
        m.find_untrusted(prog);
        m
    }

    fn push(&mut self, it: Item) -> usize {
        self.items.push(it);
        self.items.len() - 1
    }

    fn add_list(&mut self, v: &[DataItem], parent: Option<usize>, linkage: bool, classes: &[(usize, usize)]) -> Vec<usize> {
        // which redefinition group each entry is in
        let mut group: HashMap<String, usize> = HashMap::new();
        for it in v {
            if let Some(r) = &it.redefines {
                let g = match group.get(r) {
                    Some(g) => *g,
                    None => self.class(),
                };
                group.insert(r.clone(), g);
                if let Some(n) = &it.name {
                    group.insert(n.clone(), g);
                }
            }
        }
        let mut out = vec![];
        for (k, it) in v.iter().enumerate() {
            let g = it
                .redefines
                .as_ref()
                .or(it.name.as_ref())
                .and_then(|n| group.get(n))
                .copied();
            let mut c = classes.to_vec();
            if let Some(g) = g {
                c.push((g, k));
            }
            if matches!(it.level, 88) {
                if let (Some(n), Some(p)) = (&it.name, parent) {
                    self.conds.entry(n.clone()).or_default().push(CondName {
                        parent: p,
                        values: it.condition_values.clone(),
                    });
                }
                continue;
            }
            if let Some(e) = &it.constant {
                if let Some(n) = &it.name {
                    self.constants.insert(n.clone(), e.clone());
                }
                continue;
            }
            out.push(self.add(it, parent, None, linkage, &c));
        }
        out
    }

    fn add(&mut self, it: &DataItem, parent: Option<usize>, file: Option<&str>, linkage: bool, classes: &[(usize, usize)]) -> usize {
        let mut dims = parent.map(|p| self.items[p].dims.clone()).unwrap_or_default();
        for o in it.occurs.iter().chain(&it.inner_occurs) {
            dims.push((o.max, o.depending_on.clone()));
        }
        let n = it.occurs.iter().chain(&it.inner_occurs).map(|o| o.max as u64).product::<u64>().max(1);
        let real_kids = it.children.iter().any(|c| !matches!(c.level, 88 | 66));
        let external = it.external || parent.map(|p| self.items[p].external).unwrap_or(false);
        let mut classes = classes.to_vec();
        let rename_class = self.class();
        if it.children.iter().any(|c| c.level == 66) {
            classes.push((rename_class, 0));
        }
        let id = self.push(Item {
            name: it.name.clone(),
            parent,
            children: vec![],
            ty: if real_kids { Ty::Group } else { ty_of(it) },
            size: size_of(it) / n,
            dims,
            value: it.value.clone(),
            pic: it.picture.as_ref().map(|p| format!("PIC {}", p.text)).unwrap_or_default(),
            file: file.map(|f| f.to_string()),
            linkage,
            external,
            redefines: it.redefines.is_some() || parent.map(|p| self.items[p].redefines).unwrap_or(false),
            indexes: it.occurs.iter().flat_map(|o| o.indexed_by.clone()).collect(),
            classes: classes.clone(),
        });
        if let Some(n) = &it.name {
            self.names.entry(n.clone()).or_default().push(id);
        }
        for ix in self.items[id].indexes.clone() {
            let i = self.push(Item {
                name: Some(ix.clone()),
                parent: None,
                children: vec![],
                ty: Ty::Num(index_num()),
                size: 4,
                dims: vec![],
                value: None,
                pic: "index".into(),
                file: None,
                linkage: false,
                external: false,
                redefines: false,
                indexes: vec![],
                classes: vec![],
            });
            self.names.entry(ix).or_default().push(i);
        }
        let (renames, kids): (Vec<_>, Vec<_>) = it.children.iter().partition(|c| c.level == 66);
        let kids: Vec<DataItem> = kids.into_iter().cloned().collect();
        let ch = self.add_list(&kids, Some(id), linkage, &classes);
        self.items[id].children = ch;
        for r in renames {
            // overlaps everything in its record
            let i = self.add(r, None, file, linkage, &[(rename_class, 1)]);
            self.items[i].ty = Ty::Other;
        }
        id
    }

    fn matches(&self, id: usize, quals: &[String]) -> bool {
        let mut at = Some(id);
        let mut q = quals.iter().peekable();
        while let (Some(i), Some(want)) = (at.and_then(|i| self.items[i].parent), q.peek()) {
            if self.items[i].name.as_ref() == Some(want) {
                q.next();
            }
            at = Some(i);
        }
        if let Some(want) = q.peek() {
            let root = self.root(id);
            if self.items[root].file.as_ref() == Some(want) {
                q.next();
            }
        }
        q.peek().is_none()
    }

    pub fn root(&self, mut id: usize) -> usize {
        while let Some(p) = self.items[id].parent {
            id = p;
        }
        id
    }

    pub fn find(&self, id: &Ident) -> Option<usize> {
        self.names
            .get(&id.name)?
            .iter()
            .copied()
            .find(|&i| self.matches(i, &id.qualifiers))
    }

    /// An 88: its item, as the reference that holds the value, and its values.
    pub fn find_cond(&self, id: &Ident) -> Option<(&CondName, Ident)> {
        let c = self.conds.get(&id.name)?.iter().find(|c| {
            let p = &self.items[c.parent];
            match id.qualifiers.first() {
                Some(q) if p.name.as_ref() == Some(q) => self.matches(c.parent, &id.qualifiers[1..]),
                _ => self.matches(c.parent, &id.qualifiers),
            }
        })?;
        let mut parent = id.clone();
        parent.name = self.items[c.parent].name.clone()?;
        parent.qualifiers = self.qualifiers(c.parent);
        Some((c, parent))
    }

    fn qualifiers(&self, id: usize) -> Vec<String> {
        if self.names.get(self.items[id].name.as_ref().unwrap()).map(|v| v.len()) == Some(1) {
            return vec![];
        }
        let mut v = vec![];
        let mut at = self.items[id].parent;
        while let Some(p) = at {
            v.extend(self.items[p].name.clone());
            at = self.items[p].parent;
        }
        v
    }

    /// The elementary items under `id` (or itself).
    pub fn leaves(&self, id: usize) -> Vec<usize> {
        if self.items[id].children.is_empty() {
            return vec![id];
        }
        self.items[id].children.iter().flat_map(|&c| self.leaves(c)).collect()
    }

    pub fn show(&self, id: usize) -> String {
        let it = &self.items[id];
        let n = it.name.clone().unwrap_or_else(|| "FILLER".into());
        if it.pic.is_empty() || it.pic == "index" {
            n
        } else {
            format!("{} {}", n, it.pic)
        }
    }

    pub fn is_number(&self, o: &Operand) -> bool {
        match o {
            Operand::Ident { ident } => {
                ident.refmod.is_none()
                    && match self.find(ident) {
                        Some(i) => matches!(self.items[i].ty, Ty::Num(_)),
                        None => self.constants.contains_key(&ident.name),
                    }
            }
            Operand::Literal { lit } => matches!(lit.kind, LitKind::Numeric | LitKind::Float),
            Operand::Figurative { fig } => *fig == Figurative::Zero,
            Operand::LengthOf { .. } => true,
            Operand::Function { call } => NUMERIC_FUNCTIONS.contains(&call.name.as_str()),
            _ => false,
        }
    }

    /// Same layout, names aside: a group MOVE copies item by item.
    pub fn same_layout(&self, a: usize, b: usize) -> bool {
        let (x, y) = (&self.items[a], &self.items[b]);
        let own = |i: &Item| {
            let up = i.parent.map(|p| self.items[p].dims.len()).unwrap_or(0);
            i.dims[up..].iter().map(|d| (d.0, d.1.is_some())).collect::<Vec<_>>()
        };
        x.ty == y.ty
            && x.size == y.size
            && x.children.len() == y.children.len()
            && x.classes.is_empty()
            && y.classes.is_empty()
            && x.children
                .iter()
                .zip(&y.children)
                .all(|(&p, &q)| own(&self.items[p]) == own(&self.items[q]) && own(&self.items[p]).iter().all(|d| !d.1) && self.same_layout(p, q))
    }

    /// What a statement itself writes (not its nested statements), and how.
    pub fn writes(&self, s: &Stmt) -> Vec<(Ident, How)> {
        use How::*;
        let mut v: Vec<(Ident, How)> = vec![];
        let targets = |t: &[Target], v: &mut Vec<(Ident, How)>| {
            v.extend(t.iter().map(|t| (t.ident.clone(), Typed)));
        };
        let file = |f: &str, v: &mut Vec<(Ident, How)>| {
            for id in self.file_status.get(f).into_iter().flatten() {
                v.push((id.clone(), Bytes));
            }
        };
        let records = |f: &str, v: &mut Vec<(Ident, How)>| {
            for &r in self.files.get(f).into_iter().flatten() {
                if let Some(n) = &self.items[r].name {
                    let mut id = Ident::simple(n, Default::default());
                    id.qualifiers = vec![f.to_string()];
                    v.push((id, Bytes));
                }
            }
        };
        match s {
            Stmt::Accept { target, .. } => v.push((target.clone(), Bytes)),
            Stmt::Move { from, to, corresponding } => {
                for t in to {
                    let how = match self.find(t) {
                        _ if *corresponding || t.refmod.is_some() => Bytes,
                        Some(i) => match &self.items[i].ty {
                            Ty::Num(_) if self.is_number(from) => Typed,
                            Ty::Num(_) | Ty::Group => Bytes,
                            _ => Typed,
                        },
                        None => Bytes,
                    };
                    v.push((t.clone(), how));
                }
            }
            Stmt::Add { to, giving, .. } | Stmt::Subtract { from: to, giving, .. } => {
                targets(if giving.is_empty() { to } else { giving }, &mut v)
            }
            Stmt::Multiply { by, giving, .. } => targets(if giving.is_empty() { by } else { giving }, &mut v),
            Stmt::Divide { targets: t, giving, remainder, .. } => {
                targets(if giving.is_empty() { t } else { giving }, &mut v);
                v.extend(remainder.iter().map(|r| (r.clone(), Typed)));
            }
            Stmt::Compute { targets: t, .. } => targets(t, &mut v),
            Stmt::Initialize { targets: t, .. } => v.extend(t.iter().map(|t| (t.clone(), Typed))),
            Stmt::Perform { kind: PerformKind::Varying { clauses, .. }, .. } => {
                v.extend(clauses.iter().map(|c| (c.var.clone(), Typed)))
            }
            Stmt::Call { using, returning, program, .. } => {
                if let Operand::Literal { lit } = program {
                    if lit.value.starts_with(crate::desugar::MARK_PREFIX) && !lit.value.starts_with("CPP:RECV") {
                        return v;
                    }
                }
                for a in using {
                    if let (PassMode::Reference, Some(Operand::Ident { ident })) = (a.mode, &a.value) {
                        v.push((ident.clone(), Bytes));
                    }
                }
                v.extend(returning.iter().map(|r| (r.clone(), Bytes)));
                for (i, it) in self.items.iter().enumerate() {
                    if it.external && it.parent.is_none() {
                        v.extend(self.items[i].name.iter().map(|n| (Ident::simple(n, Default::default()), Bytes)));
                    }
                }
                v.push((Ident::simple("RETURN-CODE", Default::default()), Typed));
            }
            Stmt::String { into, pointer, .. } => {
                v.push((into.clone(), Bytes));
                v.extend(pointer.iter().map(|p| (p.clone(), Typed)));
            }
            Stmt::Unstring { into, pointer, tallying, counts, .. } => {
                for t in into {
                    v.push((t.target.clone(), Bytes));
                    v.extend(t.delimiter_in.iter().map(|p| (p.clone(), Bytes)));
                    v.extend(t.count_in.iter().map(|p| (p.clone(), Typed)));
                }
                v.extend(pointer.iter().chain(tallying).chain(counts).map(|p| (p.clone(), Typed)));
            }
            Stmt::Inspect { target, tallying, replacing, converting } => {
                v.extend(tallying.iter().map(|t| (t.counter.clone(), Typed)));
                if let (Operand::Ident { ident }, true) = (target, !replacing.is_empty() || converting.is_some()) {
                    v.push((ident.clone(), Bytes));
                }
            }
            Stmt::Set { targets: t, action } => {
                for o in t {
                    if let Operand::Ident { ident } = o {
                        match action {
                            SetAction::ToTrue | SetAction::ToFalse => {
                                if let Some((_, p)) = self.find_cond(ident) {
                                    v.push((p, Typed));
                                }
                            }
                            _ => v.push((ident.clone(), Typed)),
                        }
                    }
                }
            }
            Stmt::Search { table, varying, .. } => {
                if let Some(t) = self.find(table) {
                    v.extend(self.items[t].indexes.first().map(|n| (Ident::simple(n, Default::default()), Typed)));
                }
                v.extend(varying.iter().map(|p| (p.clone(), Typed)));
            }
            Stmt::Read { file: f, into, .. } => {
                records(f, &mut v);
                file(f, &mut v);
                v.extend(into.iter().map(|p| (p.clone(), Bytes)));
            }
            Stmt::Return { file: f, into, .. } => {
                records(f, &mut v);
                v.extend(into.iter().map(|p| (p.clone(), Bytes)));
            }
            Stmt::Open { entries } => entries.iter().flat_map(|e| &e.files).for_each(|f| file(f, &mut v)),
            Stmt::Close { files } => files.iter().for_each(|f| file(f, &mut v)),
            Stmt::Delete { file: f, .. } | Stmt::Start { file: f, .. } | Stmt::Unlock { file: f } => file(f, &mut v),
            Stmt::Write { record, from, .. } | Stmt::Rewrite { record, from, .. } => {
                if let Some(i) = self.find(record) {
                    if let Some(f) = self.items[self.root(i)].file.clone() {
                        file(&f, &mut v);
                        // a written record area is undefined afterwards
                        records(&f, &mut v);
                    }
                }
                let _ = from;
            }
            Stmt::Release { record, .. } => v.push((record.clone(), Bytes)),
            Stmt::Sort { file: f, .. } => {
                if self.files.contains_key(&f.name) {
                    records(&f.name, &mut v);
                } else {
                    v.push((f.clone(), Bytes));
                }
            }
            Stmt::Merge { file: f, .. } => records(f, &mut v),
            Stmt::Allocate { target, returning, .. } => {
                v.push((target.clone(), Bytes));
                v.extend(returning.iter().map(|p| (p.clone(), Bytes)));
            }
            Stmt::Free { targets } => v.extend(targets.iter().map(|p| (p.clone(), Bytes))),
            _ => {}
        }
        v
    }

    /// Elementary items a write of `id` changes: its own, and what overlaps them.
    pub fn touched(&self, id: usize) -> BTreeSet<usize> {
        let mut s = BTreeSet::new();
        for l in self.leaves(id) {
            s.insert(l);
            s.extend(self.overlaps[l].iter().copied());
        }
        s
    }

    fn find_untrusted(&mut self, prog: &Program) {
        let mut bad = HashSet::new();
        // COMP too: its bytes can hold more than its PICTURE says
        let garbage = |m: &Model, l: usize| matches!(&m.items[l].ty, Ty::Num(n) if !n.native);
        let under_value = |m: &Model, l: usize| {
            let mut at = m.items[l].parent;
            while let Some(p) = at {
                if m.items[p].value.is_some() {
                    return true;
                }
                at = m.items[p].parent;
            }
            false
        };
        for (i, it) in self.items.iter().enumerate() {
            if it.children.is_empty() && garbage(self, i) {
                let r = &self.items[self.root(i)];
                if r.file.is_some() || it.linkage || it.external || !self.overlaps[i].is_empty() || under_value(self, i) {
                    bad.insert(i);
                }
            }
        }
        // group moves between equal layouts pass on whatever the source had
        let mut copies: Vec<(usize, usize)> = vec![];
        for st in prog.statements() {
            if let Stmt::Move { from: Operand::Ident { ident }, to, corresponding: false } = &st.stmt {
                if let Some(f) = self.find(ident).filter(|_| ident.refmod.is_none()) {
                    let mut all = true;
                    for t in to {
                        match self.find(t) {
                            Some(t2) if t.refmod.is_none() && self.same_layout(f, t2) => copies.push((f, t2)),
                            _ => all = false,
                        }
                    }
                    if all {
                        continue;
                    }
                }
            }
            for (id, how) in self.writes(&st.stmt) {
                if how == How::Bytes {
                    if let Some(i) = self.find(&id) {
                        bad.extend(self.touched(i).into_iter().filter(|&l| garbage(self, l)));
                    }
                }
            }
        }
        loop {
            let n = bad.len();
            for &(f, t) in &copies {
                for (a, b) in self.leaves(f).into_iter().zip(self.leaves(t)) {
                    if bad.contains(&a) {
                        bad.insert(b);
                    }
                }
            }
            if bad.len() == n {
                break;
            }
        }
        self.untrusted = bad;
    }
}

/// Intrinsic functions that give a number.
pub const NUMERIC_FUNCTIONS: &[&str] = &[
    "ABS", "ACOS", "ANNUITY", "ASIN", "ATAN", "BYTE-LENGTH", "COS", "DATE-OF-INTEGER", "DATE-TO-YYYYMMDD",
    "DAY-OF-INTEGER", "DAY-TO-YYYYDDD", "E", "EXP", "EXP10", "FACTORIAL", "FRACTION-PART", "HIGHEST-ALGEBRAIC",
    "INTEGER", "INTEGER-OF-DATE", "INTEGER-OF-DAY", "INTEGER-PART", "LENGTH", "LOG", "LOG10", "LOWEST-ALGEBRAIC",
    "MEAN", "MEDIAN", "MIDRANGE", "MOD", "NUMVAL", "NUMVAL-C", "NUMVAL-F", "ORD", "ORD-MAX", "ORD-MIN", "PI",
    "PRESENT-VALUE", "RANDOM", "RANGE", "REM", "SECONDS-PAST-MIDNIGHT", "SIGN", "SIN", "SQRT",
    "STANDARD-DEVIATION", "STORED-CHAR-LENGTH", "SUM", "TAN", "TEST-DATE-YYYYMMDD", "TEST-DAY-YYYYDDD",
    "TEST-NUMVAL", "VARIANCE", "YEAR-TO-YYYY",
];

// ---------------------------------------------------------------- arithmetic

/// An arithmetic statement as assignments: each target gets the value of its expression.
pub struct Arith {
    pub sets: Vec<(Target, Expr)>,
    /// REMAINDER: (item, dividend, divisor)
    pub remainder: Option<(Ident, Expr, Expr)>,
}

pub fn op_expr(o: &Operand) -> Expr {
    Expr::Operand { operand: o.clone() }
}

pub fn bin(op: BinOp, l: Expr, r: Expr) -> Expr {
    Expr::Binary { op, left: Box::new(l), right: Box::new(r) }
}

fn sum(v: &[Operand]) -> Option<Expr> {
    v.iter().map(op_expr).reduce(|a, b| bin(BinOp::Add, a, b))
}

fn id_expr(i: &Ident) -> Expr {
    op_expr(&Operand::Ident { ident: i.clone() })
}

pub fn arith(s: &Stmt) -> Option<Arith> {
    let mut remainder = None;
    let sets = match s {
        Stmt::Add { corresponding: false, operands, to, giving, .. } => {
            let e = sum(operands)?;
            if giving.is_empty() {
                to.iter().map(|t| (t.clone(), bin(BinOp::Add, id_expr(&t.ident), e.clone()))).collect()
            } else {
                let e = to.iter().fold(e, |a, t| bin(BinOp::Add, a, id_expr(&t.ident)));
                giving.iter().map(|t| (t.clone(), e.clone())).collect()
            }
        }
        Stmt::Subtract { corresponding: false, operands, from, giving, .. } => {
            let e = sum(operands)?;
            if giving.is_empty() {
                from.iter().map(|t| (t.clone(), bin(BinOp::Sub, id_expr(&t.ident), e.clone()))).collect()
            } else {
                let e = bin(BinOp::Sub, id_expr(&from.first()?.ident), e);
                giving.iter().map(|t| (t.clone(), e.clone())).collect()
            }
        }
        Stmt::Multiply { operand, by, by_operand, giving, .. } => {
            let e = op_expr(operand);
            match by_operand {
                Some(b) => {
                    let e = bin(BinOp::Mul, e, op_expr(b));
                    giving.iter().map(|t| (t.clone(), e.clone())).collect()
                }
                None => by.iter().map(|t| (t.clone(), bin(BinOp::Mul, id_expr(&t.ident), e.clone()))).collect(),
            }
        }
        Stmt::Divide { operand, into, targets, other, giving, remainder: rem, .. } => match other {
            Some(o) => {
                let (n, d) = if *into { (op_expr(o), op_expr(operand)) } else { (op_expr(operand), op_expr(o)) };
                remainder = rem.as_ref().map(|r| (r.clone(), n.clone(), d.clone()));
                let e = bin(BinOp::Div, n, d);
                giving.iter().map(|t| (t.clone(), e.clone())).collect()
            }
            None => targets
                .iter()
                .map(|t| (t.clone(), bin(BinOp::Div, id_expr(&t.ident), op_expr(operand))))
                .collect(),
        },
        Stmt::Compute { targets, expr, .. } => targets.iter().map(|t| (t.clone(), expr.clone())).collect(),
        _ => return None,
    };
    Some(Arith { sets, remainder })
}

// ---------------------------------------------------------------- conditions

pub fn not(c: Cond) -> Cond {
    match c {
        Cond::Not { cond } => *cond,
        Cond::Relation { left, op, right } => Cond::Relation { left, op: op.negate(), right },
        Cond::Class { operand, class, not } => Cond::Class { operand, class, not: !not },
        c => Cond::Not { cond: Box::new(c) },
    }
}

pub fn and(a: Cond, b: Cond) -> Cond {
    Cond::And { left: Box::new(a), right: Box::new(b) }
}

pub fn or(a: Cond, b: Cond) -> Cond {
    Cond::Or { left: Box::new(a), right: Box::new(b) }
}

pub fn rel(l: Expr, op: RelOp, r: Expr) -> Cond {
    Cond::Relation { left: l, op, right: r }
}

/// The condition under which one WHEN line is chosen (earlier WHENs aside).
/// None: nothing to test (ANY).
pub fn when_cond(subjects: &[EvalSubject], objects: &[EvalObject]) -> Option<Cond> {
    let mut all: Option<Cond> = None;
    for (s, o) in subjects.iter().zip(objects) {
        let truth = |want: bool, c: &Cond| if want { c.clone() } else { not(c.clone()) };
        let c = match (s, o) {
            (_, EvalObject::Any) => continue,
            (EvalSubject::True, EvalObject::Cond { cond }) => truth(true, cond),
            (EvalSubject::False, EvalObject::Cond { cond }) => truth(false, cond),
            (EvalSubject::Cond { cond }, EvalObject::True) => truth(true, cond),
            (EvalSubject::Cond { cond }, EvalObject::False) => truth(false, cond),
            (EvalSubject::True, EvalObject::True) | (EvalSubject::False, EvalObject::False) => continue,
            (EvalSubject::Expr { expr }, EvalObject::Value { not: n, from, thru }) => {
                let c = match thru {
                    None => rel(expr.clone(), RelOp::Eq, from.clone()),
                    Some(t) => and(
                        rel(expr.clone(), RelOp::Ge, from.clone()),
                        rel(expr.clone(), RelOp::Le, t.clone()),
                    ),
                };
                if *n {
                    not(c)
                } else {
                    c
                }
            }
            (EvalSubject::True, EvalObject::Value { not: n, from: Expr::Operand { operand: Operand::Ident { ident } }, thru: None }) => {
                truth(!n, &Cond::Name { ident: ident.clone() })
            }
            (EvalSubject::False, EvalObject::Value { not: n, from: Expr::Operand { operand: Operand::Ident { ident } }, thru: None }) => {
                truth(*n, &Cond::Name { ident: ident.clone() })
            }
            // something this doesn't know: a condition nothing can be said about
            _ => Cond::Omitted { ident: Ident::simple("CPP-UNKNOWN", Default::default()), not: false },
        };
        all = Some(match all {
            None => c,
            Some(a) => and(a, c),
        });
    }
    all
}

// ---------------------------------------------------------------- paragraphs

pub struct Para {
    pub name: String,
    pub section: String,
    pub pos: cobfront::diag::Pos,
    pub body: Vec<Statement>,
}

pub fn paragraphs(pd: &ProcedureDivision) -> Vec<Para> {
    let mut v = vec![];
    for s in &pd.sections {
        for p in &s.paragraphs {
            v.push(Para {
                name: p.name.clone(),
                section: s.name.clone(),
                pos: p.pos,
                body: p.sentences.iter().flat_map(|s| s.statements.iter().cloned()).collect(),
            });
        }
    }
    v
}

/// The paragraphs `PERFORM from THRU thru` runs: first and last.
pub fn perform_range(paras: &[Para], t: &PerformTarget) -> Option<(usize, usize)> {
    let split = |n: &str| -> (String, Option<String>) {
        for sep in [" OF ", " IN "] {
            if let Some((a, b)) = n.split_once(sep) {
                return (a.trim().to_string(), Some(b.trim().to_string()));
            }
        }
        (n.to_string(), None)
    };
    let find = |n: &str| -> Option<(usize, usize)> {
        let (n, sec) = split(n);
        if let Some(i) = paras.iter().position(|p| p.name == n && sec.as_ref().map(|s| *s == p.section).unwrap_or(true)) {
            return Some((i, i));
        }
        let a = paras.iter().position(|p| p.section == n)?;
        let b = paras.iter().rposition(|p| p.section == n)?;
        Some((a, b))
    };
    let (a, mut b) = find(&t.from)?;
    if let Some(t) = &t.thru {
        b = find(t)?.1;
    }
    Some((a, b))
}

/// Elementary items the statements write, with everything they PERFORM.
pub fn all_writes(m: &Model, paras: &[Para], body: &[Statement], seen: &mut HashSet<usize>, out: &mut BTreeSet<usize>) {
    for st in body {
        for (id, _) in m.writes(&st.stmt) {
            if let Some(i) = m.find(&id) {
                out.extend(m.touched(i));
            }
        }
        let mut targets = vec![];
        match &st.stmt {
            Stmt::Perform { target: Some(t), .. } => targets.push(t.clone()),
            Stmt::GoTo { targets: t, .. } => {
                targets.extend(t.iter().map(|n| PerformTarget { from: n.clone(), thru: None }))
            }
            Stmt::Sort { input, output, .. } => {
                if let SortInput::Procedure { target } = input {
                    targets.push(target.clone());
                }
                if let SortOutput::Procedure { target } = output {
                    targets.push(target.clone());
                }
            }
            Stmt::Merge { output: SortOutput::Procedure { target }, .. } => targets.push(target.clone()),
            _ => {}
        }
        for t in targets {
            if let Some((a, b)) = perform_range(paras, &t) {
                for p in a..=b {
                    if seen.insert(p) {
                        all_writes(m, paras, &paras[p].body, seen, out);
                    }
                }
            }
        }
        for b in children(&st.stmt) {
            all_writes(m, paras, b, seen, out);
        }
    }
}
