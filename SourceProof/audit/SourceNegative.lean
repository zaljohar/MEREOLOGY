import SourceCompleteness

namespace SourceAudit
open Mereology

theorem full (h : KelleyMorse.SourceConsistent ∧ True) :
    Paired.SyntacticallyConsistent Paired.Axiom :=
  KelleyMorse.finite_tree_relative_consistency h.1

end SourceAudit
