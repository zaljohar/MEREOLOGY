import SourceCompleteness

namespace SourceAudit
open Mereology

theorem full (h : KelleyMorse.SourceConsistent) :
    Paired.SyntacticallyConsistent Paired.Axiom :=
  KelleyMorse.finite_tree_relative_consistency h

#print axioms full
end SourceAudit
