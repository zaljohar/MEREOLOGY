import Mereology.PairedAxioms

namespace Mereology.Paired.Formula

/-- Injective reindexing of both free and bound variables. -/
def reindex (r : Nat → Nat) : Formula → Formula
  | .equal i j => .equal (r i) (r j)
  | .part i j => .part (r i) (r j)
  | .labels i j => .labels (r i) (r j)
  | .pair i j k => .pair (r i) (r j) (r k)
  | .neg p => .neg (reindex r p)
  | .conj p q => .conj (reindex r p) (reindex r q)
  | .ex i p => .ex (r i) (reindex r p)

theorem reindex_correct {D : Type u} (M : Structure D) (r : Nat → Nat)
    (hr : Function.Injective r) (f : Formula) (v : Nat → D) :
    (f.reindex r).realize M v ↔ f.realize M (v ∘ r) := by
  induction f generalizing v with
  | equal | part | labels | pair => rfl
  | neg p ih => exact not_congr (ih v)
  | conj p q hp hq => exact and_congr (hp v) (hq v)
  | ex i p ih =>
    apply exists_congr
    intro x
    have e : assign v (r i) x ∘ r = assign (v ∘ r) i x := by
      funext j
      by_cases h : j = i
      · subst j
        simp
      · have h' : r j ≠ r i := fun e => h (hr e)
        simp [assign, h, h']
    exact (ih _).trans (e ▸ Iff.rfl)

def swap (j : Nat) (i : Nat) : Nat :=
  if i = 0 then j else if i = j then 0 else i

theorem swap_involutive (j i : Nat) : swap j (swap j i) = i := by
  by_cases h : j = 0
  · subst j
    by_cases e : i = 0 <;> simp [swap, e]
  · by_cases hi : i = 0
    · subst i
      simp [swap, h]
    · by_cases hij : i = j
      · subst i
        simp [swap, h]
      · simp [swap, hi, hij]

theorem swap_injective (j : Nat) : Function.Injective (swap j) :=
  fun {a b} h => (swap_involutive j a).symm.trans ((congrArg (swap j) h).trans (swap_involutive j b))

theorem swap_assign {D : Type u} (j : Nat) (v : Nat → D) (x : D) :
    assign (v ∘ swap j) 0 x ∘ swap j = assign v j x := by
  funext i
  by_cases hi : i = j
  · subst i
    by_cases hj : j = 0 <;> simp [swap, hj]
  · have h : swap j i ≠ 0 :=
      fun he => hi ((swap_involutive j i).symm.trans (he ▸ (by simp [swap])))
    simp [Function.comp_def, assign, hi, h, swap_involutive]

end Mereology.Paired.Formula
