From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From Calculus Require HornReplay HornSchedule HornAgenda.

(* Extract only the independent specification and certificate checker.
   The production Rust engine never invokes OCaml or links a prover. *)
Extraction Language OCaml.
Set Extraction Output Directory ".".
Extraction "horn.ml" HornSchedule.schedule HornAgenda.solve HornReplay.check.
