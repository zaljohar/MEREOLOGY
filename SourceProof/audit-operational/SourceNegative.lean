import SourceCompleteness
import Mereology.OperationalEquiInterpretability

namespace SourceAudit
open Mereology

theorem full :
    Paired.OperationalEquiInterpretability.{0} ∧
    (KelleyMorse.SourceConsistent ∧ True → Paired.SyntacticallyConsistent Paired.OperationalAxiom) :=
  ⟨Paired.operational_equi_interpretability,
    fun h => KelleyMorse.finite_tree_operational_relative_consistency h.1⟩

#print axioms full
end SourceAudit
