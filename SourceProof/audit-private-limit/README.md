# Full private-limit ON equiconsistency audit

The fixed challenge combines mutual interpretability with the exact
syntactic equivalence between MK with represented Global Choice in
Foundation LK and the paired base plus homogeneity and private-limit ON
in the repository's natural deduction. The negative control changes the
source consistency side by conjoining True.

Build SourceProof with the pinned Lean 4.36 toolchain. In this directory,
set AUDIT_SOURCE_PACKAGE to the absolute path of that package and
AUDIT_LEAN_BIN to the directory containing the toolchain and checkers.

    ./export-audit.sh
    ./with-foundation.sh lean --trust=0 SemanticAudit.lean

The induction fixture is FiniteTreeInduction.lean in the main package.
Run the workspace replay once per argument: comparator, paranoid,
con-leche, con-ron, nanoda, and lean4lean. NanoDa and Lean4Lean comprise the
fifth lock. The Comparator's nested sandbox is disabled for the workspace
replay. The negative control is expected to fail comparison because it
changes the fixed statement. Export checksums and replay receipts record
the audited proof.

## Semantic audit scope

| Audit | Checked evidence |
| --- | --- |
| S1 | The guarded forward translation and capture-free reverse translation preserve realization. |
| S2 | The source axiom compiler and the exact paired homogeneity and private-limit naming sentences agree with their semantic definitions. |
| S3 | Realization covers the full paired axiom family and the quotient's two-sorted axiom schemas. |
| S4 | The forward model uses one represented finite-tree domain. The reverse model uses one graph quotient with represented Global Choice. |
| S5 | Represented ordinal histories, the arbitrary paired-formula induction fixture, reverse name minimization, and quotient order types. |
| S6 | The full export depends only on propext, Classical.choice, and Quot.sound. |
| S7 | Both syntactic consistency implications. The reverse uses exact paired completeness, realization of the private-limit theory record, and LK soundness in the interpreted model. |

## Results on the full theorem

| Lock | Result |
| --- | --- |
| 1. Comparator and default kernel | Passed. The changed-statement control was rejected as expected. |
| 2. Lean paranoid kernel | Passed. |
| 3. Con-leche | Passed in verified mode, 11,347 declarations. |
| 4. Con-ron | Passed in verified mode, 11,347 declarations. |
| 5. NanoDa and Lean4Lean | Both passed. Lean4Lean checked 11,348 declarations. |

All seven semantic audits passed, including both syntactic implications
in S7. The nested sandbox could not set its UID map, so Comparator replay
used the workspace sandbox with the nested sandbox disabled.
