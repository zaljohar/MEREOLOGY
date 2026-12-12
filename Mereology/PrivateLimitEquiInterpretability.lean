import Mereology.PrivateLimitTreeModel
import Mereology.PrivateLimitReverseInterpretation

namespace Mereology.KelleyMorse

universe u

variable {U Cl : Type u} {N : TwoSortedModel U Cl}

open OrdinalStages

/-- The represented histories with private limit tags, interpreted as
nonempty represented classes of finite trees. -/
theorem finite_tree_privateLimit_translates (T : KelleyMorse N) (hGC : N.GlobalChoice) :
    ∃ (D : Type u) (M : Paired.Structure D) (I : Paired.ClassPairInterpretation N M),
      Paired.PrivateLimitTheory M ∧
      ∀ p, Paired.PrivateLimitAxiom p → ∀ v : Nat → D,
        (I.translate (Γ := []) (fun i => .inr (I.repr (v i))) p).holds N.noParams := by
  obtain ⟨g,hf,hb⟩ := hGC
  let G : ReverseGlobalChoice.Enumeration (N := N) := ⟨g,hf,hb⟩
  let C := T.toAxioms
  let E := ReverseGlobalChoice.coding C G
  let S := ReverseGlobalChoice.limitTags C G
  let H := RepresentedHistories.hierarchy C E S
  obtain ⟨a,ha⟩ := RepresentedHistories.admittedClass C E S
  let A : RepresentedProfiles.Admission C E H := ⟨a,ha⟩
  let B := (E.historyEncoding C).codedStages C S.scheme
    (RepresentedHistories.classRepresentations C E S)
  let I := AmbientProfileTrees.interpretation C E H A
  have h := AmbientProfileTrees.tree_privateLimit_theory C E H A B
    (ReverseGlobalChoice.limitTags_limit C G) rfl
  refine ⟨_,_,I,h,fun p hp v => ?_⟩
  exact (I.translate_correct p _ _ v (fun _ => rfl)).mpr (h.realize_axiom hp v)

theorem finite_tree_privateLimit (T : KelleyMorse N) (hGC : N.GlobalChoice) :
    ∃ (D : Type u) (M : Paired.Structure D), Paired.PrivateLimitTheory M := by
  obtain ⟨D,M,_,h,_⟩ := finite_tree_privateLimit_translates T hGC
  exact ⟨D,M,h⟩

end Mereology.KelleyMorse

namespace Mereology.Paired.PrivateLimit

universe u

/-- Forward guarded interpretation and reverse primitive-language
interpretation for the exact private-limit axiom presentation. -/
def EquiInterpretability : Prop :=
  (∀ {U Cl : Type u} {N : TwoSortedModel U Cl}, KelleyMorse N → N.GlobalChoice →
    ∃ (D : Type u) (M : Structure D) (I : ClassPairInterpretation N M),
      ∀ p, PrivateLimitAxiom p → ∀ v : Nat → D,
        (I.translate (Γ := []) (fun i => .inr (I.repr (v i))) p).holds N.noParams) ∧
  (∀ {D : Type u} {M : Structure D} (T : PrivateLimitTheory M),
    ∃ (d : CoreRestriction.Domain M) (hd : (CoreRestriction.model M).Empty d),
      let N := (CoreRestriction.core T.toBaseTheory).quotientModel hd
      ∀ p, KelleyMorse.Axiom p → p.holds N N.noParams ∧
        (reverseTranslate d p).1.realize M (reverseTranslate d p).2)

theorem equi_interpretability : EquiInterpretability.{u} := by
  refine ⟨?_, fun T => reverse_interpretation T⟩
  intro U Cl N T hGC
  obtain ⟨D,M,I,_,h⟩ := KelleyMorse.finite_tree_privateLimit_translates T hGC
  exact ⟨D,M,I,h⟩

end Mereology.Paired.PrivateLimit
