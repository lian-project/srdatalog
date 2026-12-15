// Local equality codes only. Soufflé ordinals remain in the global interner.
#[derive(Default)]
struct HeapSymbols {
    ids: rustc_hash::FxHashMap<u32, u16>,
    values: Vec<u32>,
}

impl HeapSymbols {
    fn encode(&mut self, symbol: u32) -> u16 {
        *self.ids.entry(symbol).or_insert_with(|| {
            let code = u16::try_from(self.values.len())
                .expect("heap domain exceeds 65,536 symbols; regenerate without --values16");
            self.values.push(symbol);
            code
        })
    }

    fn decode(&self, code: u16) -> u32 {
        self.values[usize::from(code)]
    }
}
