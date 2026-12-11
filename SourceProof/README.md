# Syntactic relative consistency

`Mereology.KelleyMorse.finite_tree_relative_consistency` takes nonderivability of falsum in the classical first-order LK presentation of Kelley–Morse with represented Global Choice. It proves nonderivability of falsum from the closed `Paired.Axiom` sentences in the paired natural deduction calculus.

`Mereology/KelleyMorseAxioms.lean` gives the intrinsically sorted source sentences and proves their equivalence to the repository's semantic assumptions. `SourceCompleteness.lean` guards each set or class quantifier when translating those sentences to Foundation's single-sorted relational calculus. Its semantic translation lemma recovers the original two-sorted structure from a model of the translated theory. Foundation's completeness theorem supplies that model from source nonderivability. The finite-tree construction and target soundness then give the conclusion. The ED sentence and all four target schemas are checked in `Mereology/PairedAxioms.lean`.

Build this package with Lean 4.36.0 and the commit of Foundation pinned in the Lake files. The main repository retains its Lean 4.24.0 toolchain. The preparation command makes a local compatibility copy in `.generated`.

```sh
cd SourceProof
./prepare.sh
lake build
lake env lean --trust=0 Verification.lean
```

The verification file reports the axioms of the exact theorem. Only `propext`, `Classical.choice`, and `Quot.sound` are permitted in the audit.
