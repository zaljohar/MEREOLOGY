import SourceCompleteness
import Mereology.OperationalEquiInterpretability

namespace SourceAudit
open Mereology

theorem full :
    Paired.OperationalEquiInterpretability.{0} ∧
    (KelleyMorse.SourceConsistent → Paired.SyntacticallyConsistent Paired.OperationalAxiom) :=
  ⟨Paired.operational_equi_interpretability,
    KelleyMorse.finite_tree_operational_relative_consistency⟩

#print axioms full
end SourceAudit
