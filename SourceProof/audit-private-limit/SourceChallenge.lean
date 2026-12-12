import PrivateLimitFullConsistency

namespace SourceAudit
open Mereology

theorem full :
    Paired.PrivateLimit.EquiInterpretability.{0} ∧
    (KelleyMorse.SourceConsistent ↔ Paired.SyntacticallyConsistent Paired.PrivateLimitAxiom) :=
  by sorry

end SourceAudit
