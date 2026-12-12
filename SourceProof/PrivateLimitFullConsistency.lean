import PrivateLimitConsistency
import Mereology.PairedCompleteness

namespace Mereology.KelleyMorse

/-- Equiconsistency for the checked LK and paired natural-deduction
presentations of the exact private-limit theory. -/
theorem privateLimit_equiconsistent :
    SourceConsistent ↔ Paired.SyntacticallyConsistent Paired.PrivateLimitAxiom := by
  refine ⟨finite_tree_privateLimit_relative_consistency, ?_⟩
  intro h
  obtain ⟨D,M,hne,hAx⟩ := Paired.model_of_syntacticallyConsistent h
    (fun _ hp => hp.closed)
  exact source_consistent_of_privateLimit_axiomModel hne hAx

end Mereology.KelleyMorse
