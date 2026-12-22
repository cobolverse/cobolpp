//! cobolpp in the browser: COBOL++ in, COBOL out.

use serde_json::{json, Value};

/// `{"source": text, "path": name, "copybooks": {name: text}}` to `{"cobol": text}` or `{"errors": [...]}`.
fn answer(req: &Value) -> Value {
    let mut loader = cobfront::MemLoader::default();
    if let Some(books) = req["copybooks"].as_object() {
        for (name, text) in books {
            loader.add(name, text.as_str().unwrap_or(""));
        }
    }
    let path = req["path"].as_str().unwrap_or("prog.cobpp");
    match cobolpp::translate_source(req["source"].as_str().unwrap_or(""), path, &mut loader, &cobolpp::Options::default()) {
        Ok(cobol) => json!({ "cobol": cobol }),
        Err(errors) => json!({ "errors": errors }),
    }
}

// The page's side of this is loadWasm() in ../../kit.js: alloc(n), write a JSON
// request there, run(ptr, n), then read out_len() bytes at out_ptr().
static mut OUT: Vec<u8> = Vec::new();

#[no_mangle]
pub extern "C" fn alloc(n: usize) -> *mut u8 {
    let mut v = Vec::<u8>::with_capacity(n.max(1));
    let p = v.as_mut_ptr();
    std::mem::forget(v);
    p
}

#[no_mangle]
pub extern "C" fn out_ptr() -> *const u8 {
    unsafe { (*std::ptr::addr_of!(OUT)).as_ptr() }
}

#[no_mangle]
pub extern "C" fn out_len() -> usize {
    unsafe { (*std::ptr::addr_of!(OUT)).len() }
}

/// # Safety
/// `p` must come from `alloc(n)`, filled with `n` bytes. The buffer is freed here.
#[no_mangle]
pub unsafe extern "C" fn run(p: *mut u8, n: usize) {
    let bytes = Vec::from_raw_parts(p, n, n.max(1));
    let reply = match serde_json::from_slice::<Value>(&bytes) {
        Ok(req) => answer(&req),
        Err(e) => json!({ "error": e.to_string() }),
    };
    *std::ptr::addr_of_mut!(OUT) = serde_json::to_vec(&reply).unwrap_or_default();
}
