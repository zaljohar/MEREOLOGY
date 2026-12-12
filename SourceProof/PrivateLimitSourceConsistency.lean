import SourceCompleteness
import Mereology.PrivateLimitReverseInterpretation

namespace Mereology.KelleyMorse

/-- Source consistency in the checked LK calculus follows from a model of
the paired base with homogeneity and private-limit naming. -/
theorem source_consistent_of_privateLimit_model
    {D : Type} {M : Paired.Structure D}
    (T : Paired.PrivateLimitTheory M) : SourceConsistent := by
  obtain ⟨d, hd, h⟩ := Paired.PrivateLimit.reverse_interpretation T
  let N := (Paired.CoreRestriction.core T.toBaseTheory).quotientModel hd
  have hA (p : ClassFormula []) (hp : Axiom p) : p.holds N N.noParams := (h p hp).1
  obtain ⟨x, _⟩ := (axioms_iff.mp hA).1.empty
  exact source_consistent_of_model N ⟨x⟩ hA

end Mereology.KelleyMorse
