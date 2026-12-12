import Mereology.PrivateLimitComparisonFormula
import Mereology.OperationalEquiInterpretability

namespace Mereology.Paired.PrivateLimit

universe u

/-- The closed KM and Global Choice sentences hold in the quotient,
and their fixed translations hold in the primitive paired language. -/
theorem reverse_interpretation {D : Type u} {M : Structure D}
    (T : PrivateLimitTheory M) :
    ∃ (d : CoreRestriction.Domain M) (hd : (CoreRestriction.model M).Empty d),
      let N := (CoreRestriction.core T.toBaseTheory).quotientModel hd
      ∀ p, KelleyMorse.Axiom p → p.holds N N.noParams ∧
        (reverseTranslate d p).1.realize M (reverseTranslate d p).2 := by
  obtain ⟨d,hd⟩ := CoreRestriction.infinity T.toBaseTheory
  let C := CoreRestriction.core T.toBaseTheory
  let N := C.quotientModel hd.1
  have hall := KelleyMorse.axioms_iff.mpr
    ⟨CoreRestriction.quotient_is_KelleyMorse T.toBaseTheory hd.1,
      QuotientOrder.quotient_globalChoice T hd.1⟩
  refine ⟨d,hd.1,fun p hp => ⟨hall p hp,(reverseTranslate_correct d p).mpr ?_⟩⟩
  have hv : Admissible (CoreRestriction.model M) d [] Fin.elim0 := fun _ i => by cases i
  have e : C.readValuation hd.1 Fin.elim0 hv = N.noParams := by
    funext s i
    cases i
  exact (C.holds_iff_eval hd.1 p Fin.elim0 hv).mp (e.symm ▸ hall p hp)

end Mereology.Paired.PrivateLimit
