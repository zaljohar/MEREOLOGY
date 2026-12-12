import PrivateLimitFullConsistency

namespace SourceAudit
open Mereology

theorem full :
    Paired.PrivateLimit.EquiInterpretability.{0} ∧
    ((KelleyMorse.SourceConsistent ∧ True) ↔ Paired.SyntacticallyConsistent Paired.PrivateLimitAxiom) :=
  ⟨Paired.PrivateLimit.equi_interpretability,
    ⟨fun h => KelleyMorse.privateLimit_equiconsistent.mp h.1,
      fun h => ⟨KelleyMorse.privateLimit_equiconsistent.mpr h, trivial⟩⟩⟩

#print axioms full
end SourceAudit
