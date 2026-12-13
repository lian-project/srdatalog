use doop_shared::interner::{IStr, res, sym};

// A separate test binary gives this test a fresh process-global dictionary.
#[test]
fn empty_program_prepares_missing_literals_without_renumbering_inputs() {
    let existing_static = sym("static");
    let existing_object = sym("java.lang.Object");
    let anchor = sym("not a rule literal").code();

    let empty = doop_mini::run(doop_shared::Facts::default());
    assert!(empty.reachable.is_empty());
    let appended = [
        "java.lang.String",
        "abstract",
        "<java.util.prefs.Base64: void main(java.lang.String[])>",
        "<sun.java2d.loops.GraphicsPrimitiveMgr: void main(java.lang.String[])>",
        "<sun.security.provider.PolicyParser: void main(java.lang.String[])>",
        "main",
        "void(java.lang.String[])",
        "public",
        "java.lang.Cloneable",
        "java.io.Serializable",
        "<clinit>",
        "void()",
    ];
    // Check the next allocation BEFORE asking for the literals again: a lazy
    // or skipped preparation must not be concealed by sym() calls in the test.
    assert_eq!(sym("after the empty SCCs").code(), anchor + 1 + appended.len() as u32);
    for (offset, name) in appended.into_iter().enumerate() {
        let stored = IStr::from_code(anchor + 1 + offset as u32);
        assert_eq!(&*res(stored), name);
        assert_eq!(sym(name), stored);
    }
    assert_eq!(sym("static"), existing_static);
    assert_eq!(sym("java.lang.Object"), existing_object);
    let _ = doop_mini::run(doop_shared::Facts::default());
    assert_eq!(sym("after the second evaluation").code(), anchor + 2 + appended.len() as u32);
}
