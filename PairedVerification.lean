import Mereology

namespace Mereology.Paired.Verification

universe u
variable {D : Type u}

theorem paired_model_exists {M : LanguageStructure D} (T : Core M) :
    ∃ (A : Type u) (K : Structure A), BaseTheory K :=
  T.exists_pairedBase

theorem paired_model_from_KelleyMorse {U Cl : Type u} {N : TwoSortedModel U Cl}
    (T : KelleyMorse N) (hChoice : N.GlobalChoice) :
    ∃ (A : Type u) (K : Structure A), BaseTheory K := by
  obtain ⟨D, M, ⟨hM⟩⟩ := T.reverse_model hChoice
  exact hM.core.exists_pairedBase

theorem pairing_inside_schema {M : Structure D} (T : BaseTheory M)
    (v : Nat → D) (h : ∃ a, M.toLanguageStructure.Atom a ∧ M.pair (v 1) (v 2) a) :
    ∃ Z, ∀ a, M.toLanguageStructure.AtomicPart a Z ↔
      M.toLanguageStructure.Atom a ∧ M.pair (v 1) (v 2) a := by
  simpa [Formula.realize, LanguageStructure.Fusion] using T.atomicComprehension (.pair 1 2 0) v h

theorem nested_rebinding {M : Structure D} (v : Nat → D) :
    (Formula.ex 0 (.conj (.equal 0 1) (.ex 0 (.pair 0 1 2)))).realize M v ↔
      ∃ a, M.pair a (v 1) (v 2) := by
  simp only [Formula.realize, assign_same, assign_other _ _ _ _ (by decide : 1 ≠ 0),
    assign_other _ _ _ _ (by decide : 2 ≠ 0)]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨v 1, rfl, h⟩⟩

open Expansion in
theorem paired_induction {M : LanguageStructure D} (T : Core M) {d z w : D}
    (hd : M.Empty d) (hz : M.First z) (hw : M.LeastLimit w)
    (f : Formula) (v : Nat → Domain (M := M) d)
    (hZero : f.realize (model d) (assign v 0 (T.pairedCopy hd z)))
    (hStep : ∀ a b, (model d).Next a b →
      (model d).toLanguageStructure.Below b (T.pairedCopy hd w) →
      f.realize (model d) (assign v 0 a) → f.realize (model d) (assign v 0 b)) :
    ∀ a, (model d).toLanguageStructure.Below a (T.pairedCopy hd w) →
      f.realize (model d) (assign v 0 a) := by
  let p := fun a => f.realize (model d) (assign v 0 (T.pairedCopy hd a))
  let F : Defined M 1 (fun v => M.Below (v 0) w) := by open_formula
  let G : Defined M 1 (fun v => p (v 0)) :=
    Defined.ofDefinable₁ (T.pairedUnary_definable hd f v)
  let H := OpenFormula.conj F.formula (.neg G.formula)
  obtain ⟨g, u, hu⟩ := H.definable₁ M d
  have hDef : Definable₁ M (fun a => M.Below a w ∧ ¬ p a) :=
    ⟨g, u, fun x => ((and_congr (F.correct (fun _ => x))
      (not_congr (G.correct (fun _ => x)))).symm).trans (hu x)⟩
  have hInd := T.initial_induction hz hw p hDef hZero
  intro a ha
  obtain ⟨e, j, hej, rfl, eq⟩ := T.pairedBelow_are_copies hd ha
  have hew : M.Below e w := ((T.pairedCopy_inj hd).mp eq).symm ▸ hej
  apply hInd ?_ e hew
  intro i k hik hkw hi
  refine hStep _ _ ?_ ((T.pairedCopy_below hd).mpr hkw) hi
  refine ⟨(T.pairedTyped_copy hd).mpr ⟨i, hik.1.1.1, rfl⟩,
    (T.pairedTyped_copy hd).mpr ⟨k, hik.1.1.2.1, rfl⟩,
    (T.pairedCopy_below hd).mpr hik.1, ?_⟩
  rintro ⟨b, hb, hib, hbk⟩
  obtain ⟨j, _, rfl⟩ := (T.pairedTyped_copy hd).mp hb
  have hNot : j ≠ k := fun e => (T.pairedCopy_below hd).mp hbk |>.2 e
  exact T.below_asymm ((T.pairedCopy_below hd).mp hbk)
    (hik.2 j ((T.pairedCopy_below hd).mp hib) hNot)

#print axioms paired_model_exists
#print axioms paired_model_from_KelleyMorse
#print axioms pairing_inside_schema
#print axioms nested_rebinding
#print axioms paired_induction
#print axioms no_same_domain_pairing
#print axioms Translation.correct
#print axioms Formula.ofOriginal_correct
#print axioms BaseTheory.privateTag_name_in_stage
#print axioms BaseTheory.stage_set_iff
#print axioms BaseTheory.stage_type_iff
#print axioms BaseTheory.stage_member_iff
#print axioms BaseTheory.fixedTuple_unique
#print axioms BaseTheory.instructionCode_unique
#print axioms BaseTheory.stageCodes_of_injection
#print axioms BaseTheory.truthTable_of_definable_evaluation
#print axioms truthTable_agree
#print axioms Core.pairedCopy_below
#print axioms Core.pairedAtomicComprehension
#print axioms Core.pairedSuccessor
#print axioms Core.pairedLimit
#print axioms Core.pairedSize

end Mereology.Paired.Verification
