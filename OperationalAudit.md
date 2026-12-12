# Audit of the forward consistency theorem for the original ON

The checked statement is
`KelleyMorse.finite_tree_operational_relative_consistency`.
Its premise is nonderivability of contradiction from the explicit
Kelley–Morse and represented Global Choice sentences. Its conclusion is
nonderivability from the exact paired base plus the four-operation ON.
This first audit predates the full mutual-interpretability result documented below.

The main Lean 4.24 package built and the operational and induction
fixtures passed at trust level zero. The Lean 4.36 source package built and its verification fixture passed at
trust level zero. The theorem depends on `propext`, `Classical.choice`,
and `Quot.sound`. The exported solution and fixed challenge use the same
theorem wrapper as the earlier audit, with the target changed to
`Paired.OperationalAxiom`. A negative control adds a conjunct to the source
premise.

| Lock | Result on forward consistency |
| --- | --- |
| 1. Comparator, dependencies, default kernel | Accepted the solution and rejected the negative control for statement mismatch. |
| 2. Paranoid kernel | Exit 0. |
| 3. con-leche | Accepted 9,938 declarations in verified mode. |
| 4. con-ron | Accepted 9,938 declarations in verified mode. |
| 5. NanoDa and Lean4Lean | Both exited 0. Lean4Lean checked 9,939 declarations. |

This environment refused the checkers' nested bubblewrap UID mapping.
The table records the rerun on locally generated exports inside the
workspace sandbox, with Comparator's built-in sandbox disabled. It does
not attest to a separate nested-sandbox replay. Logs, fixed challenge,
negative control, and export checksums are under
`/workspace/work/operational-syntactic-audit`.

| Semantic audit | Forward endpoint evidence |
| --- | --- |
| S1. Language and binding | The source uses the checked two-sorted compiler. The paired target has a closed ON quotation in the primitive first-order language. |
| S2. Axiom fidelity | `OperationalAxiom` selects all shared base axioms and the same original four-operation ON. `OperationalTheory.realize_axiom` validates that exact target. |
| S3. Schema coverage | The base presentation quantifies over the entire paired formula type for atomic, successor and limit comprehension and Size. The checked realization uses arbitrary valuations and the same capture-free universal closure. |
| S4. Model integrity | `finite_tree_operational` supplies a single finite-tree model of the paired base and ON. |
| S5. Induction | `FiniteTreeInduction.lean` was replayed at trust level zero. Its arbitrary-formula theorem applies to the underlying finite-tree profile model and has no ED premise. |
| S6. Assumptions and dependencies | The source is KM with represented Global Choice. The kernel dependency report lists only the three accepted Lean axioms. |
| S7. Syntactic consistency | The new end-to-end forward theorem uses checked source completeness, the finite-tree model, exact ON target axiom realization, and paired soundness. |

The seven rows characterize the forward theorem. In particular, they
supply neither a kernel certificate for the reverse interpretation nor
a certificate for the bounded rudimentary computations on the stage data.


## Subsequent kernel checks

The operational verification fixture now checks the full reverse core
restriction and the KM quotient axioms, the order-type enumeration from a
represented set-like order, and all four bounded selectors on set-coded
stage data. These intermediate results isolate the ON-to-represented-order bridge used in the full proof below.
The lock logs above still apply to the forward consistency theorem.

## Full interpretation audit

The full audit target is the conjunction of
`Paired.OperationalEquiInterpretability` and the explicit forward
syntactic relative-consistency implication. The proof
`Paired.operational_equi_interpretability` uses the original
four-operation ON axiom with the same paired base axioms and schemas.
The KM source includes represented Global Choice.

| Semantic audit | Full endpoint evidence |
| --- | --- |
| S1. Language and binding | The forward translation guards quantifiers by its class domain. The reverse compiler uses the guarded two-sorted graph translation and the verified relocation of numbered coordinates. `reverseTranslate_correct` checks realization in the primitive paired language. |
| S2. Axiom fidelity | `OperationalAxiom` includes the original ON quotation and the shared base. `KelleyMorse.axioms_iff` checks the exact KM source, including represented ordinal enumeration. |
| S3. Schema coverage | `OperationalTheory.realize_axiom` covers all paired formula instances. `CoreRestriction.core` transfers the core schemas through quantifier guards, and the quotient checks all two-sorted class comprehension, separation, and replacement instances. |
| S4. Model integrity | The forward proof uses one finite-tree model. The reverse proof constructs the comparison in one graph quotient and obtains represented Global Choice in that same quotient using set-sized predecessor segments. |
| S5. Induction | `FiniteTreeInduction.lean` checks induction for arbitrary paired formulas in the forward model. The reverse minimization uses the paired Foundation axiom, and the order-type construction uses represented subclasses of the quotient. |
| S6. Assumptions and dependencies | The full Lean endpoint has dependencies `propext`, `Classical.choice`, and `Quot.sound`. The choice enumeration in the reverse quotient is actually represented by a class. |
| S7. Syntactic consistency | The audited conjunction includes the exact forward LK-to-paired nonderivability implication from the original S7 criterion. The reverse result checks all translated KM axioms. No reverse nonderivability claim for the paired proof calculus is asserted here. |

The separate bounded-stage computation results certify all four ON
selectors when the stage support and its type and membership tables
are provided as sets. There is no additional constructible-coverage
axiom on the KM side.

The full export was built with Lean 4.36. The main project built with
Lean 4.24, and both the full operational verification fixture and the
induction fixture passed with `--trust=0`. The semantic audit fixture
passed on the same `SourceAudit.full` used for the external checkers.

The full export and local replay logs are under
`/workspace/work/operational-equi-audit`. Reproduction fixtures and
export checksums are in `SourceProof/audit-operational`. The workspace
replay was used because the nested runner could not set its UID mapping.

| Lock | Result on the full export |
| --- | --- |
| 1. Comparator, dependencies, default kernel | Accepted the solution. Rejected the changed-premise control for statement mismatch. |
| 2. Lean paranoid kernel | Exit 0. |
| 3. con-leche | Accepted 10,875 declarations in verified single-worker mode. |
| 4. con-ron | Accepted 10,875 declarations in verified single-worker mode. |
| 5. NanoDa and Lean4Lean | Both exited 0. Lean4Lean checked 10,876 declarations. |

All seven semantic checks passed at their stated scope. In particular,
S7 checks the original forward nonderivability claim bundled with the
full interpretation theorem. The reverse clause of the interpretation
checks the realization of the closed KM axiom translations in the
primitive paired language.
