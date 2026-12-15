//! Dominance.qll:71,79: strict transitive closure of the CodeQL immediate
//! dominator or post-dominator relation. Input columns are (node, parent).
#![recursion_limit = "2048"]
#![allow(non_snake_case, unused_variables)]
use datalog_codeql_blocks::{
    Result,
    dominance::{Edge, load, verify, verify_ordered, windows},
};
use std::{env, path::Path};

mod forest;

include!(concat!(env!("OUT_DIR"), "/closure.rs"));

include!(concat!(env!("OUT_DIR"), "/linear.rs"));

// Any positive path length has the unique form 8k + r, 1 <= r <= 8.
// Seed lengths 1..8 before recursion. Every step then extends each delta
// row by eight via the small edge index, without expanding all anchors in
// a single final join. Multiple paths to one ancestor still count once.
include!(concat!(env!("OUT_DIR"), "/seeded.rs"));

include!("../driver.rs");
