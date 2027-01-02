//! Conservative, opt-in source optimizations for plain GnuCOBOL programs.
//! Nothing changes storage layout or the original paragraph definitions.
use crate::lower::children_mut;
use crate::model::{Model, Ty};
use cobfront::ast::*;
use std::collections::{HashMap, HashSet};

fn simple(id: &Ident) -> bool {
    id.qualifiers.is_empty() && id.subscripts.is_empty() && id.refmod.is_none()
}

/// Only signed native 32-bit counters with plain scalar storage. In GnuCOBOL
/// 3.2, unsigned negative results differ between COMPUTE and SUBTRACT;
/// do not optimize unsigned arithmetic or decimal/rounded arithmetic.
fn native_counters(prog: &Program, m: &Model) -> HashSet<String> {
    prog.data
        .working_storage
        .iter()
        .filter_map(|it| {
            let name = it.name.as_ref()?;
            if !matches!(&it.usage, Some(Usage::FixedBinary { word, signed: true })
            if word == "BINARY-LONG")
                || !it.children.is_empty()
                || it.occurs.is_some()
                || !it.inner_occurs.is_empty()
                || it.external
                || it.global
                || it.based
                || it.redefines.is_some()
                || it.renames.is_some()
                || m.items
                    .iter()
                    .filter(|i| i.name.as_ref() == Some(name))
                    .count()
                    != 1
            {
                return None;
            }
            let idx = m.find(&Ident::simple(name, it.pos))?;
            if !m.overlaps[idx].is_empty() || m.items[idx].redefines {
                return None;
            }
            match &m.items[idx].ty {
                Ty::Num(n)
                    if n.native
                        && n.scale == 0
                        && n.lo == i32::MIN as i128
                        && n.hi == i32::MAX as i128 =>
                {
                    Some(name.clone())
                }
                _ => None,
            }
        })
        .collect()
}

fn arithmetic(s: &Stmt, counters: &HashSet<String>) -> Option<Stmt> {
    let Stmt::Compute {
        targets,
        expr,
        handlers,
    } = s
    else {
        return None;
    };
    if !handlers.is_empty() || targets.len() != 1 || targets[0].rounded.is_some() {
        return None;
    }
    let target = &targets[0].ident;
    if !simple(target) || !counters.contains(&target.name) {
        return None;
    }
    let Expr::Binary { op, left, right } = expr else {
        return None;
    };
    let Expr::Operand {
        operand: Operand::Ident { ident },
    } = left.as_ref()
    else {
        return None;
    };
    if !simple(ident) || ident.name != target.name {
        return None;
    }
    let Expr::Operand {
        operand: Operand::Literal { lit },
    } = right.as_ref()
    else {
        return None;
    };
    if lit.kind != LitKind::Numeric || !lit.value.parse::<i32>().is_ok_and(|n| n >= 0) {
        return None;
    }
    // No intermediate MOVE, no alias/re-evaluation hazard, one arithmetic operation.
    let operands = vec![Operand::Literal { lit: lit.clone() }];
    match op {
        BinOp::Add => Some(Stmt::Add {
            corresponding: false,
            operands,
            to: targets.clone(),
            giving: vec![],
            handlers: vec![],
        }),
        BinOp::Sub => Some(Stmt::Subtract {
            corresponding: false,
            operands,
            from: targets.clone(),
            giving: vec![],
            handlers: vec![],
        }),
        _ => None,
    }
}

fn rewrite_arithmetic(body: &mut [Statement], counters: &HashSet<String>) {
    for s in body {
        for b in children_mut(&mut s.stmt) {
            rewrite_arithmetic(b, counters);
        }
        if let Some(replacement) = arithmetic(&s.stmt, counters) {
            s.stmt = replacement;
        }
    }
}

const MAX_LEAF: usize = 48;
const MAX_EXPANSION: usize = 256;

/// Check and clone one sentence of an acyclic leaf. An EXIT PARAGRAPH in an
/// IF/EVALUATE at the outer level becomes EXIT PERFORM of the one-iteration
/// wrapper. Reject one inside any existing loop; it would exit the wrong loop.
fn leaf_body(body: &mut [Statement], loop_depth: usize, size: &mut usize) -> bool {
    for s in body {
        *size += 1;
        if *size > MAX_LEAF
            || cobfront::printer::statement(s, 0)
                .to_ascii_uppercase()
                .contains("FUNCTION ")
        {
            return false;
        }
        let nested_loop = match &mut s.stmt {
            Stmt::Move { .. }
            | Stmt::Initialize { .. }
            | Stmt::Inspect { .. }
            | Stmt::Continue
            | Stmt::Exit {
                kind: ExitKind::Plain,
            } => false,
            Stmt::Add { handlers, .. }
            | Stmt::Subtract { handlers, .. }
            | Stmt::Multiply { handlers, .. }
            | Stmt::Divide { handlers, .. }
            | Stmt::Compute { handlers, .. }
            | Stmt::String { handlers, .. }
            | Stmt::Unstring { handlers, .. }
                if handlers.is_empty() =>
            {
                false
            }
            Stmt::If {
                then, otherwise, ..
            } if matches!(then, Branch::Statements { .. })
                && !matches!(otherwise, Some(Branch::NextSentence)) =>
            {
                false
            }
            Stmt::Evaluate { .. } => false,
            Stmt::Perform {
                target: None,
                body: Some(_),
                ..
            } => true,
            Stmt::Exit {
                kind: ExitKind::Paragraph,
            } if loop_depth == 0 => {
                s.stmt = Stmt::Exit {
                    kind: ExitKind::Perform { cycle: false },
                };
                false
            }
            // No calls, ranges, transfers, NEXT SENTENCE, external I/O, other
            // exits or exception handlers. A leaf cannot recursively call itself.
            _ => return false,
        };
        for b in children_mut(&mut s.stmt) {
            if !leaf_body(b, loop_depth + usize::from(nested_loop), size) {
                return false;
            }
        }
    }
    true
}

fn inline_calls(
    body: &mut [Statement],
    leaves: &HashMap<String, (Vec<Statement>, usize)>,
    budget: &mut usize,
) {
    for s in body {
        for b in children_mut(&mut s.stmt) {
            inline_calls(b, leaves, budget);
        }
        let Stmt::Perform {
            target: Some(target),
            kind: PerformKind::Once,
            body: None,
        } = &s.stmt
        else {
            continue;
        };
        if target.thru.is_some() {
            continue;
        }
        let Some((leaf, size)) = leaves.get(&target.from) else {
            continue;
        };
        if *size > *budget {
            continue;
        }
        *budget -= size;
        let count = Operand::Literal {
            lit: Literal {
                text: "1".into(),
                value: "1".into(),
                kind: LitKind::Numeric,
            },
        };
        let wrapper = Stmt::Perform {
            target: None,
            kind: PerformKind::Times { count },
            body: Some(leaf.clone()),
        };
        s.stmt = wrapper;
    }
}

fn inline_leaves(pd: &mut ProcedureDivision) {
    if !pd.declaratives.is_empty() {
        return;
    }
    let mut counts: HashMap<String, usize> = HashMap::new();
    for section in &pd.sections {
        if !section.name.is_empty() {
            *counts.entry(section.name.clone()).or_default() += 1;
        }
        for para in &section.paragraphs {
            *counts.entry(para.name.clone()).or_default() += 1;
        }
    }
    let mut leaves = HashMap::new();
    for section in &pd.sections {
        for para in &section.paragraphs {
            if para.name.is_empty() || counts[&para.name] != 1 || para.sentences.len() != 1 {
                continue;
            }
            let mut body = para.sentences[0].statements.clone();
            let mut size = 0;
            if !body.is_empty() && leaf_body(&mut body, 0, &mut size) {
                leaves.insert(para.name.clone(), (body, size));
            }
        }
    }
    let mut budget = MAX_EXPANSION;
    for section in &mut pd.sections {
        for para in &mut section.paragraphs {
            for sentence in &mut para.sentences {
                inline_calls(&mut sentence.statements, &leaves, &mut budget);
            }
        }
    }
}

pub(crate) fn run(prog: &mut Program, m: &Model, native: bool, inline: bool) {
    if prog.environment.debugging_mode {
        return;
    }
    let counters = if native {
        native_counters(prog, m)
    } else {
        HashSet::new()
    };
    let Some(pd) = &mut prog.procedure else {
        return;
    };
    if !pd.declaratives.is_empty() {
        return;
    }
    if native {
        for section in &mut pd.sections {
            for para in &mut section.paragraphs {
                for sentence in &mut para.sentences {
                    rewrite_arithmetic(&mut sentence.statements, &counters);
                }
            }
        }
    }
    if inline {
        inline_leaves(pd);
    }
}
