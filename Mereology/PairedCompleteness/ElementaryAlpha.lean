import Mereology.PairedCompleteness.Structural
import Mereology.PairedCompleteness.Henkin
namespace Mereology.Paired.Henkin

/-- Universally closed forward implication for a fresh binder change. -/
theorem closed_alpha_forward {Ax : Formula → Prop} {p : Formula} {x y z : Nat}
    (hxy : x ≠ y) (hy : bound p ≤ y) (hb : ¬ Binds x p)
    (hxz : x ≠ z) {ys : List Nat} (hz : z ∉ ys) :
    Derives Ax []
      ((((.ex x p : Formula).implication (.ex y (instantiate x y p)))).allSlots ys) := by
  let q := instantiate x y p
  let r := Formula.conj (.ex x p) (.neg (.ex y q))
  apply Derives.allSlots_of_local ys z hz
  intro Γ hΓ
  apply Derives.negIntro
  have hr : Derives Ax (r :: Γ) r := .hyp (by simp)
  have hrf : ¬ r.Free x := by
    intro hf
    exact hf.elim (fun h => h.1 rfl) (fun h => instantiate_not_free p hxy h.2)
  have hfresh (f : Formula) (hf : f ∈ r :: Γ) : ¬ f.Free x := by
    intro hfree
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hrf hfree
    · exact (hΓ f hf x hfree).elim hrf hxz
  exact .contradiction (rename_exists (.conjLeft hr) hfresh hxy hy hb) (.conjRight hr)

/-- Universally closed reverse implication for a fresh binder change. -/
theorem closed_alpha_backward {Ax : Formula → Prop} {p : Formula} {x y z : Nat}
    (hy : bound p ≤ y) (hyz : y ≠ z) {ys : List Nat} (hz : z ∉ ys) :
    Derives Ax []
      ((((.ex y (instantiate x y p) : Formula).implication (.ex x p))).allSlots ys) := by
  let q := instantiate x y p
  let r := Formula.conj (.ex y q) (.neg (.ex x p))
  have hp : ¬ p.Free y := fun h => Nat.not_lt_of_ge hy (lt_bound_of_free h)
  apply Derives.allSlots_of_local ys z hz
  intro Γ hΓ
  apply Derives.negIntro
  have hr : Derives Ax (r :: Γ) r := .hyp (by simp)
  have hrf : ¬ r.Free y := by
    intro hf
    exact hf.elim (fun h => h.1 rfl) (fun h => hp h.2)
  have hfresh (f : Formula) (hf : f ∈ r :: Γ) : ¬ f.Free y := by
    intro hfree
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hrf hfree
    · exact (hΓ f hf y hfree).elim hrf hyz
  apply Derives.contradiction _ (.conjRight hr)
  apply Derives.exElim hfresh (q := .ex x p) (fun h => hp h.2) (.conjLeft hr)
  exact .exIntro (instantiate_substitution x y p hy) (.hyp (by simp [q]))

end Mereology.Paired.Henkin
