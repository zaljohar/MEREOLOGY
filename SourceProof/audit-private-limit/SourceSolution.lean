import PrivateLimitFullConsistency

namespace SourceAudit
open Mereology

theorem full :
    Paired.PrivateLimit.EquiInterpretability.{0} ∧
    (KelleyMorse.SourceConsistent ↔ Paired.SyntacticallyConsistent Paired.PrivateLimitAxiom) :=
  ⟨Paired.PrivateLimit.equi_interpretability, KelleyMorse.privateLimit_equiconsistent⟩

#print axioms full
end SourceAudit
