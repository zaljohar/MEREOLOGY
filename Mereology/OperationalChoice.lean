import Mereology.OperationalNames

namespace Mereology.Paired.BaseTheory

universe u
variable {D : Type u} {M : Paired.Structure D} (T : Paired.BaseTheory M)
include T

/-- Restricted Foundation minimizes any nonempty definable collection of types. -/
theorem least_definable_types (f : Formula) (v : Nat → D)
    (hTypes : ∀ x, M.toLanguageStructure.Atom x → f.realize M (assign v 0 x) → M.IsType x)
    (hExists : ∃ x, M.IsType x ∧ f.realize M (assign v 0 x)) :
    ∃! r, (M.IsType r ∧ f.realize M (assign v 0 r)) ∧
      ∀ x, M.IsType x → f.realize M (assign v 0 x) → x ≠ r →
        M.toLanguageStructure.Below r x := by
  obtain ⟨a, ha, hf⟩ := hExists
  obtain ⟨Z, hZ⟩ := T.atomicComprehension f v ⟨a, ha.1.1, hf⟩
  have hPart (x : D) :
      M.toLanguageStructure.AtomicPart x Z ↔
        M.IsType x ∧ f.realize M (assign v 0 x) := by
    rw [hZ]
    exact ⟨fun ⟨hAtom, hForm⟩ => ⟨hTypes x hAtom hForm, hForm⟩,
      fun ⟨hType, hForm⟩ => ⟨hType.1.1, hForm⟩⟩
  obtain ⟨r, ⟨hr, hLeast⟩, hUnique⟩ := T.foundation Z
    (fun x hx => ((hPart x).mp hx).1)
  refine ⟨r, ⟨(hPart r).mp hr, ?_⟩, ?_⟩
  · exact fun x hx hForm hn => hLeast x ((hPart x).mpr ⟨hx, hForm⟩) hn
  · rintro x ⟨hx, hMin⟩
    exact hUnique x ⟨(hPart x).mpr hx, fun y hy hn =>
      hMin y ((hPart y).mp hy).1 ((hPart y).mp hy).2 hn⟩

/-- Two distinct type atoms are compared by the Foundation minimum of their fusion. -/
theorem type_trichotomy {a b : D} (ha : M.IsType a) (hb : M.IsType b) :
    a = b ∨ M.toLanguageStructure.Below a b ∨ M.toLanguageStructure.Below b a := by
  classical
  by_cases e : a = b
  · exact Or.inl e
  let f := Formula.neg (.conj (.neg (.equal 0 1)) (.neg (.equal 0 2)))
  let v : Nat → D := fun i => if i = 1 then a else b
  have h (x : D) : f.realize M (assign v 0 x) ↔ x = a ∨ x = b := by
    by_cases hx : x = a <;> simp [f, v, Formula.realize, hx]
  obtain ⟨r, ⟨⟨_, hr⟩, hLeast⟩, _⟩ :=
    T.least_definable_types f v
      (fun x _ hx => ((h x).mp hx).elim (fun eq => eq.symm ▸ ha) (fun eq => eq.symm ▸ hb))
      ⟨a, ha, (h a).mpr (Or.inl rfl)⟩
  rcases (h r).mp hr with rfl | rfl
  · exact Or.inr (Or.inl (hLeast b hb ((h b).mpr (Or.inr rfl)) (Ne.symm e)))
  · exact Or.inr (Or.inr (hLeast a ha ((h a).mpr (Or.inl rfl)) e))

end Mereology.Paired.BaseTheory
