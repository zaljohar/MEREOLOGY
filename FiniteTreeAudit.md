# Finite-tree relative consistency audit

## Verified endpoints

- `Mereology.KelleyMorse.finite_tree_relative_consistency` proves that if classical first-order LK derives no contradiction from the explicit Kelley–Morse and represented Global Choice axioms, the paired natural deduction calculus derives no contradiction from `Paired.Axiom`.
- `Mereology.KelleyMorse.source_model` uses Foundation's completeness theorem and the checked translation of the sorted source sentences to obtain a Kelley–Morse model with represented Global Choice.
- `Mereology.KelleyMorse.finite_tree_full` gives the finite-tree model. Its `Paired.Theory` proof includes internal ED. `finite_tree_full_of_definableEnumeration` uses the parameter-free enumeration hypothesis of the repository's audited reverse theorem.
- `Mereology.Paired.Axiom.closed` verifies that every target axiom is a sentence. `Paired.Theory.realize_axiom` verifies the entire axiom presentation in the finite-tree model, including closed instances of all four schemas and the internal ED sentence.

The main Lean 4.24.0 build completed 95 jobs. `Verification.lean`, `FiniteTreeVerification.lean`, `FiniteTreeInduction.lean`, and `PairedVerification.lean` passed under `--trust=0`. The original verification log matched the baseline. The Lean 4.36.0 SourceProof build completed 2,269 jobs, and its `Verification.lean` passed under `--trust=0`. Its transitive axiom dependencies are exactly `propext`, `Classical.choice`, and `Quot.sound`.

The separate [SourceProof package](SourceProof/README.md) pins the version of Foundation used for classical first-order completeness. Its generated compatibility copy lets the main project retain its existing toolchain.

## Five locks

The checkers replayed the transitive export of `SourceAudit.full`, the wrapper around the syntactic relative consistency theorem.

| Lock | Result |
| --- | --- |
| 1. Comparator and dependency check | Pass. The fixed challenge matched the solution, the permitted dependency check passed, and the default kernel accepted the proof. A negative control with a changed source premise was rejected for statement mismatch. |
| 2. Lean paranoid kernel | Pass. Exit 0. |
| 3. con-leche | Pass. Accepted 10,645 declarations in verified single-worker mode. |
| 4. con-ron | Pass. Accepted 10,645 declarations in verified single-worker mode. |
| 5. NanoDa and Lean4Lean | Pass. Both exited 0. Lean4Lean checked 10,646 declarations. |

Comparator used the evidence archive's bubblewrap adapter to handle unavailable mount targets. The independent checker replays used separate network-disabled bubblewrap sandboxes. The challenge, wrapper, negative control, checksums, logs, and exit codes are in `SourceProof/audit`. The full exports and replay commands are in `/workspace/work/source-completeness`.

## Seven semantic audits

| Audit | Result | Evidence |
| --- | --- | --- |
| S1. Language and binding | Pass | `ClassFormula` distinguishes the set and class sorts. `compileSource_correct` verifies the guarded translation. The target language uses equality, parthood, labeling, and a ternary pairing graph. The paired verifier checks nested rebinding, and the schema embedding preserves binding and valuation. |
| S2. Axiom fidelity | Pass | `KelleyMorse.axioms_iff` checks the complete source presentation, including the ordinal enumeration form of Global Choice. Every target axiom sentence is validated. The stage codes, parameter tuples, formula code, and truth table in ED are aggregate witnesses in the constructed model. |
| S3. Schema coverage | Pass | Source class comprehension covers all two-sorted formulas and parameters. Target atomic, successor and limit comprehension and Size cover arbitrary paired formulas and arbitrary valuations. The axiom instances are universally closed using capture-free embedding. |
| S4. Model integrity | Pass | The same finite-tree aggregate model satisfies the base axioms and ED. Closure and stage bounds use ordinal recursion in the ambient model. |
| S5. Induction fidelity | Pass | `induction_below_omega` verifies induction on the actual finite-tree model for every paired formula with arbitrary parameters. The finite-index proofs characterize the predecessors of each standard numeral. |
| S6. Assumptions and dependencies | Pass | The source consistency assumption is about LK derivations from Kelley–Morse with represented Global Choice. The complete theorem depends only on the three permitted Lean axioms. |
| S7. Syntactic consistency | Pass | `finite_tree_relative_consistency` connects source nonderivability to target nonderivability through checked source completeness, the finite-tree model, exact target axiom validation, and target soundness. |

The earlier audit of the semantic model-existence endpoint remains in `/workspace/work/finite-tree-audit-436`.
