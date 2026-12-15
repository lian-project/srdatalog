// A context key is a fixed-width tuple of symbol codes, never its hash.
// Each generated analysis runs on one thread with independent namespaces
// for caller and heap records. A one-field record uses its symbol directly.
struct Contexts<const N: usize> {
    codes: rustc_hash::FxHashMap<[u32; N], u32>,
    keys: Vec<[u32; N]>,
}

impl<const N: usize> Contexts<N> {
    fn new() -> Self {
        Self { codes: Default::default(), keys: Vec::new() }
    }

    fn intern(&mut self, key: [u32; N]) -> u32 {
        *self.codes.entry(key).or_insert_with(|| {
            let id = u32::try_from(self.keys.len()).expect("context dictionary exhausted");
            self.keys.push(key);
            id
        })
    }

    fn report(&self, name: &str) {
        eprintln!("dictionary\t{name}\tentries={}\tkey_bytes={}\tforward_capacity={}\treverse_capacity={}",
                  self.keys.len(), N * 4, self.codes.capacity(), self.keys.capacity());
    }
}
