import Mereology.OperationalComparisonFormula
import Mereology.OperationalSentence
import Mereology.KelleyMorseAxioms

namespace Mereology.Paired

universe u

/-- Compile a closed KM sentence all the way to the primitive paired
language, using an admissible graph parameter in the restricted core. -/
noncomputable def reverseTranslate {D : Type u} {M : Structure D}
    (d : CoreRestriction.Domain M) (p : ClassFormula []) : Formula × (Nat → D) :=
  let Q := CoreRestriction.GraphSource.make
    (Interpretation.translate (CoreRestriction.model M) d p) d
  ⟨Q.place Fin.elim0 0, fun i => (Q.params ((i-64)/4)).val⟩

theorem reverseTranslate_correct {D : Type u} {M : Structure D}
    (d : CoreRestriction.Domain M) (p : ClassFormula []) :
    (reverseTranslate d p).1.realize M (reverseTranslate d p).2 ↔
      p.eval (CoreRestriction.model M) d Fin.elim0 := by
  unfold reverseTranslate
  let Q := CoreRestriction.GraphSource.make
    (Interpretation.translate (CoreRestriction.model M) d p) d
  have hp (j : Nat) : (Q.params ((64+4*j+0-64)/4)).val = (Q.params j).val :=
    congrArg (fun i => (Q.params i).val) (by omega)
  rw [Q.place_correct Fin.elim0
    (fun {a _} _ => Fin.elim0 a) (fun i => Fin.elim0 i) 0 _ hp]
  constructor
  · rintro ⟨v,_,hv⟩
    have e : v = Fin.elim0 := funext fun i => Fin.elim0 i
    exact (Interpretation.translate_correct _ d p Fin.elim0).mp (e ▸ hv)
  · intro h
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,(Interpretation.translate_correct _ d p _).mpr h⟩

/-- The exact two-model interpretation result, with represented Global
Choice on the KM side and the original four-operation ON on the paired side.

The forward interpretation translates every target axiom in the ambient
KM model. The reverse interpretation uses the restricted core and the
bisimulation quotient, whose sorted source axioms all hold. -/
def OperationalEquiInterpretability : Prop :=
    (∀ {U Cl : Type u} {N : TwoSortedModel U Cl}, KelleyMorse N → N.GlobalChoice →
      ∃ (D : Type u) (M : Structure D) (I : ClassPairInterpretation N M),
        ∀ p, OperationalAxiom p → ∀ v : Nat → D,
          (I.translate (Γ := []) (fun i => .inr (I.repr (v i))) p).holds N.noParams) ∧
    (∀ {D : Type u} {M : Structure D} (T : OperationalTheory M),
      ∃ (d : CoreRestriction.Domain M) (hd : (CoreRestriction.model M).Empty d),
        let N := (CoreRestriction.core T.toBaseTheory).quotientModel hd
        ∀ p, KelleyMorse.Axiom p → p.holds N N.noParams ∧
          (reverseTranslate d p).1.realize M (reverseTranslate d p).2)

theorem operational_equi_interpretability : OperationalEquiInterpretability.{u} := by
  constructor
  · intro U Cl N T h
    exact T.finite_tree_translates_operational_axioms h
  · intro D M T
    obtain ⟨d,hd⟩ := CoreRestriction.infinity T.toBaseTheory
    let C := CoreRestriction.core T.toBaseTheory
    let N := C.quotientModel hd.1
    have hall := KelleyMorse.axioms_iff.mpr
      ⟨CoreRestriction.quotient_is_KelleyMorse T.toBaseTheory hd.1,
        CoreRestriction.quotient_globalChoice T hd.1⟩
    refine ⟨d,hd.1,fun p hp => ⟨hall p hp,(reverseTranslate_correct d p).mpr ?_⟩⟩
    have hv : Admissible (CoreRestriction.model M) d [] Fin.elim0 :=
      fun _ i => by cases i
    have e : C.readValuation hd.1 Fin.elim0 hv = N.noParams := by
      funext s i
      cases i
    exact (C.holds_iff_eval hd.1 p Fin.elim0 hv).mp (e.symm ▸ hall p hp)

end Mereology.Paired
