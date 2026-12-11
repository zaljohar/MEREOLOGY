import Mereology.Core

namespace Mereology

universe u
variable {D : Type u} {M : LanguageStructure D}

def Formula.Free (i : Nat) : Formula → Prop
  | .falsum => False
  | .equal j k | .part j k | .labels j k => i = j ∨ i = k
  | .conj p q | .disj p q | .imp p q | .iff p q => p.Free i ∨ q.Free i
  | .neg p => p.Free i
  | .all j p | .ex j p => i ≠ j ∧ p.Free i

/-- Satisfaction depends only on the values of free variables. -/
theorem Formula.realize_congr (f : Formula) (v w : Nat → D)
    (h : ∀ i, f.Free i → v i = w i) : f.realize M v ↔ f.realize M w := by
  induction f generalizing v w with
  | falsum => rfl
  | equal j k | part j k | labels j k =>
    have hj := h j (Or.inl rfl)
    have hk := h k (Or.inr rfl)
    simp only [Formula.realize, hj, hk]
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | iff p q hp hq =>
    have hl := hp v w (fun i hi => h i (Or.inl hi))
    have hr := hq v w (fun i hi => h i (Or.inr hi))
    simp only [Formula.realize, hl, hr]
  | neg p hp =>
    have h' := hp v w h
    simp only [Formula.realize, h']
  | all j p hp | ex j p hp =>
    have h' (x : D) :
        p.realize M (assign v j x) ↔ p.realize M (assign w j x) := by
      apply hp
      intro i hi
      by_cases e : i = j
      · subst i
        simp
      · simp only [assign_other _ _ _ _ e, h i ⟨e, hi⟩]
    simp only [Formula.realize, h']

def EmptyNamed (S : ExternalSatisfaction M) (x : D) : Prop :=
  ∃ f : Formula, ∃ v : Nat → D,
    (∀ i, i ≠ 0 → f.Free i → M.Empty (v i)) ∧
      ∀ y, S.sat f (assign v 0 y) ↔ y = x

def PureEmptyNamed (M : LanguageStructure D) (x : D) : Prop :=
  ∃ f : Formula, ∃ v : Nat → D,
    (∀ i, i ≠ 0 → f.Free i → M.Empty (v i)) ∧
      ∀ y, f.realize M (assign v 0 y) ↔ y = x

theorem empty_named_iff (S : ExternalSatisfaction M) (x : D) :
    EmptyNamed S x ↔ PureEmptyNamed M x := by
  constructor
  · rintro ⟨f, v, hv, h⟩
    exact ⟨f, v, hv, fun y => (S.correct f (assign v 0 y)).symm.trans (h y)⟩
  · rintro ⟨f, v, hv, h⟩
    exact ⟨f, v, hv, fun y => (S.correct f (assign v 0 y)).trans (h y)⟩

/-- The final axiom in the external satisfaction presentation. Core schemes
continue to range over the original two-relation language. -/
structure FullTheory (M : LanguageStructure D) where
  core : Core M
  satisfaction : ExternalSatisfaction M
  everySetNamed : ∀ x, M.Labeled x → EmptyNamed satisfaction x

theorem satisfaction_expansion (T : Core M)
    (h : ∀ x, M.Labeled x → PureEmptyNamed M x) : Nonempty (FullTheory M) := by
  let S := ExternalSatisfaction.standard M
  exact ⟨⟨T, S, fun x hx => (empty_named_iff S x).mpr (h x hx)⟩⟩

theorem full_theory_iff :
    Nonempty (FullTheory M) ↔ Core M ∧ (∀ x, M.Labeled x → PureEmptyNamed M x) := by
  constructor
  · rintro ⟨T⟩
    exact ⟨T.core, fun x hx => (empty_named_iff T.satisfaction x).mp (T.everySetNamed x hx)⟩
  · rintro ⟨T, h⟩
    exact satisfaction_expansion T h

end Mereology
