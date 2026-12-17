//! Single implementations for procedural macros and offline compilation.
#![forbid(unsafe_code)]
use cq_lang_datalog_storage as storage;
use proc_macro2::TokenStream;

mod canonical;
mod hasher;
mod schedule;

pub use schedule::schedule;

pub fn canonical(source: &storage::Program, args: TokenStream) -> syn::Result<storage::Program> {
    canonical::storage(source, syn::parse2(args)?)
}

pub fn hasher(source: &storage::Program, args: TokenStream) -> syn::Result<storage::Program> {
    hasher::storage(source, syn::parse2(args)?)
}
