import Mereology.PairedCompleteness.Henkin
namespace Mereology.Paired.Henkin

/-- Binders avoid the parameter pool and the currently enclosing
binders. An atomic occurrence uses a parameter or an enclosing slot. -/
def Scoped (param active : Nat → Prop) : Formula → Prop
  | .equal x y | .part x y | .labels x y =>
    (param x ∨ active x) ∧ (param y ∨ active y)
  | .pair x y z =>
    (param x ∨ active x) ∧ (param y ∨ active y) ∧ (param z ∨ active z)
  | .neg p => Scoped param active p
  | .conj p q => Scoped param active p ∧ Scoped param active q
  | .ex x p => ¬ param x ∧ ¬ active x ∧ Scoped param (fun i => i = x ∨ active i) p

abbrev Regular (param : Nat → Prop) := Scoped param (fun _ => False)

theorem scoped_free {param active : Nat → Prop} {p : Formula} {i : Nat}
    (h : Scoped param active p) (hi : p.Free i) : param i ∨ active i := by
  induction p generalizing active with
  | equal x y | part x y | labels x y =>
    rcases hi with rfl | rfl
    · exact h.1
    · exact h.2
  | pair x y z =>
    rcases hi with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  | neg p ih => exact ih h hi
  | conj p q ihp ihq => exact hi.elim (ihp h.1) (ihq h.2)
  | ex x p ih =>
    rcases ih h.2.2 hi.2 with hp | he | ha
    · exact Or.inl hp
    · exact (hi.1 he).elim
    · exact Or.inr ha

theorem scoped_not_binds {param active : Nat → Prop} {p : Formula} {x : Nat}
    (h : Scoped param active p) (hx : active x) : ¬ Binds x p := by
  induction p generalizing active with
  | equal | part | labels | pair => exact id
  | neg p ih => exact ih h hx
  | conj p q ihp ihq =>
    exact fun hbind => hbind.elim (ihp h.1 hx) (ihq h.2 hx)
  | ex i p ih =>
    rintro (rfl | hb)
    · exact h.2.1 hx
    · exact ih h.2.2 (Or.inr hx) hb

theorem scoped_instantiate {param active : Nat → Prop} {p : Formula} {x y : Nat}
    (h : Scoped param active p) (hx : active x) (hy : param y) :
    Scoped param (fun i => active i ∧ i ≠ x) (instantiate x y p) := by
  have replace {S : Nat → Prop} (i : Nat) (hi : param i ∨ S i) :
      param (replaceVar x y i) ∨ (S (replaceVar x y i) ∧ replaceVar x y i ≠ x) := by
    by_cases e : i = x
    · exact Or.inl (by simpa [replaceVar,e] using hy)
    · simpa only [replaceVar,if_neg e] using hi.elim Or.inl (fun h => Or.inr ⟨h,e⟩)
  induction p generalizing active with
  | equal i j | part i j | labels i j => exact ⟨replace i h.1,replace j h.2⟩
  | pair i j k => exact ⟨replace i h.1,replace j h.2.1,replace k h.2.2⟩
  | neg p ih => exact ih h hx
  | conj p q ihp ihq => exact ⟨ihp h.1 hx,ihq h.2 hx⟩
  | ex i p ih =>
    have hne : i ≠ x := fun e => h.2.1 (e.symm ▸ hx)
    simp only [instantiate, if_neg hne, Scoped]
    refine ⟨h.1, fun hi => h.2.1 hi.1, ?_⟩
    have eq : (fun j => (j = i ∨ active j) ∧ j ≠ x) =
        (fun j => j = i ∨ active j ∧ j ≠ x) := funext fun j => propext (by
          constructor
          · intro h
            exact h.1.elim Or.inl (fun h' => Or.inr ⟨h',h.2⟩)
          · rintro (rfl | h)
            · exact ⟨Or.inl rfl,hne⟩
            · exact ⟨Or.inr h.1,h.2⟩)
    rw [← eq]
    exact ih h.2.2 (Or.inr hx)

theorem regular_witness {param : Nat → Prop} {p : Formula} {x y : Nat}
    (h : Regular param (.ex x p)) (hy : param y) :
    Regular param (instantiate x y p) := by
  have he : (fun i => (i = x ∨ False) ∧ i ≠ x) = (fun _ => False) := by
    funext i
    simp
  change Scoped param (fun _ => False) (instantiate x y p)
  rw [← he]
  exact scoped_instantiate h.2.2 (Or.inl rfl) hy

end Mereology.Paired.Henkin
