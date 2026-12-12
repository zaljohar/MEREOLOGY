import SourceCompleteness
import Mereology.OperationalEquiInterpretability

namespace SourceAudit
open Mereology

theorem full :
    Paired.OperationalEquiInterpretability.{0} ∧
    (KelleyMorse.SourceConsistent → Paired.SyntacticallyConsistent Paired.OperationalAxiom) := by
  sorry

end SourceAudit
