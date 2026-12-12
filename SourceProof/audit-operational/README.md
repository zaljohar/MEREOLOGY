# Operational interpretation audit fixtures

The three fixture files state the full operational mutual interpretation
and the original S7 forward syntactic implication. SourceSolution supplies
their proofs. SourceNegative adds a requirement to the premise of the
syntactic implication and serves as the comparator's change-of-statement
control.

Build the parent SourceProof package using its pinned toolchain and the
generated main sources. Then place this directory and the parent package's
compiled libraries on Lean's search path. Elaborate the three modules
using Lean with trust level zero. Export the transitive declarations for
SourceAudit.full with Lean's exporter, including the usual quotient,
primitive and permitted axiom declarations. The audit report identifies
the exported files by SHA-256.

Set `AUDIT_LEAN_BIN` to the directory containing the pinned toolchain and independent checkers if it differs from the workspace path.

The workspace replay script expects challenge.export, solution.export
and negative.export in its current directory. It runs the comparator,
Lean paranoid, con-leche, con-ron, NanoDa and Lean4Lean separately and
records each exit status. The workspace replay uses the task sandbox after
the nested runner's UID mapping was refused. See OperationalAudit.md for
the semantic audit and the status of each check.
