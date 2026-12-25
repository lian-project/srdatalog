# Full ddisasm translation

[Query Catalog](https://github.com/lian-project/queries/blob/main/catalog/ddisasm.md) · [All applications](../README.md)

The [rules](src/generated.rs) began as a translation of Soufflé `ddisasm.dl` and are now maintained by hand; [writing conventions](src/lib.rs). Compare results with the [reference checker](compare.py). [GPU runner](gpu) · [Smaller slice](../ddisasm).

For recursive jump-table entries, `segment_cover` indexes the largest data-segment
end among segments starting at or before the table start. The rules test the
original wrapping end address against that maximum. Only existence matters:
overlapping segments do not multiply entries, and a gap does not imply a valid
read. The [equivalence proof](../../doc/formal/proofs/calculus/SegmentCover.v)
allows the two probe addresses to be ordered either way.
