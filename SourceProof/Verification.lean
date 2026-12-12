import SourceCompleteness

namespace SourceAudit
open Mereology

theorem full (h : KelleyMorse.SourceConsistent) :
    Paired.SyntacticallyConsistent Paired.Axiom :=
  KelleyMorse.finite_tree_relative_consistency h

#print axioms full
end SourceAudit
#print axioms Mereology.KelleyMorse.finite_tree_operational_relative_consistency
