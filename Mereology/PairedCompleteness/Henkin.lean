import Mereology.PairedSoundness

namespace Mereology.Paired
namespace Henkin

/-- Bounds both formula complexity and all variable slots, including binders. -/
def bound : Formula → Nat
  | .equal x y | .part x y | .labels x y => Nat.max x y + 1
  | .pair x y z => Nat.max x (Nat.max y z) + 1
  | .neg p => bound p + 1
  | .conj p q => Nat.max (bound p) (bound q) + 1
  | .ex x p => Nat.max x (bound p) + 1

/-- Depth of the logical syntax. Variable names do not affect this measure. -/
def depth : Formula → Nat
  | .equal .. | .part .. | .labels .. | .pair .. => 0
  | .neg p | .ex _ p => depth p + 1
  | .conj p q => Nat.max (depth p) (depth q) + 1

theorem lt_bound_of_free {p : Formula} {x : Nat} (h : p.Free x) : x < bound p := by
  induction p with
  | equal i j | part i j | labels i j =>
    rcases h with rfl | rfl
    · exact Nat.lt_succ_of_le (Nat.le_max_left ..)
    · exact Nat.lt_succ_of_le (Nat.le_max_right ..)
  | pair i j k =>
    rcases h with rfl | rfl | rfl
    · exact Nat.lt_succ_of_le (Nat.le_max_left ..)
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  | neg p ih => simpa [bound] using Nat.lt.step (ih h)
  | conj p q ihp ihq =>
    rcases h with h | h
    · exact Nat.lt.step (Nat.lt_of_lt_of_le (ihp h) (Nat.le_max_left ..))
    · exact Nat.lt.step (Nat.lt_of_lt_of_le (ihq h) (Nat.le_max_right ..))
  | ex i p ih =>
    exact Nat.lt.step (Nat.lt_of_lt_of_le (ih h.2) (Nat.le_max_right ..))

def replaceVar (x y z : Nat) : Nat := if z = x then y else z

/-- Substitute a new name for the free occurrences of a single variable. -/
def instantiate (x y : Nat) : Formula → Formula
  | .equal i j => .equal (replaceVar x y i) (replaceVar x y j)
  | .part i j => .part (replaceVar x y i) (replaceVar x y j)
  | .labels i j => .labels (replaceVar x y i) (replaceVar x y j)
  | .pair i j k => .pair (replaceVar x y i) (replaceVar x y j) (replaceVar x y k)
  | .neg p => .neg (instantiate x y p)
  | .conj p q => .conj (instantiate x y p) (instantiate x y q)
  | .ex i p => if i = x then .ex i p else .ex i (instantiate x y p)

theorem instantiate_substitution (x y : Nat) (p : Formula) (h : bound p ≤ y) :
    Formula.Substitution x y p (instantiate x y p) := by
  induction p with
  | equal => exact .equal
  | part => exact .part
  | labels => exact .labels
  | pair => exact .pair
  | neg p ih => exact .neg (ih (Nat.le_trans (Nat.le_succ _) h))
  | conj p q ihp ihq =>
    exact .conj (ihp (Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_succ _) h)))
      (ihq (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_succ _) h)))
  | ex i p ih =>
    by_cases e : i = x
    · subst i
      simpa only [instantiate, if_true] using (Formula.Substitution.shadow (x := x) (y := y) (p := p))
    · simp only [instantiate, if_neg e]
      have h₁ : i < y := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left ..)) h
      exact .ex e (Nat.ne_of_lt h₁) (ih (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_succ _) h)))

/-- Whether the given slot occurs as an existential binder. -/
def Binds (i : Nat) : Formula → Prop
  | .equal .. | .part .. | .labels .. | .pair .. => False
  | .neg p => Binds i p
  | .conj p q => Binds i p ∨ Binds i q
  | .ex j p => i = j ∨ Binds i p

private theorem replace_involutive {x y i : Nat} (hi : i ≠ y) :
    replaceVar y x (replaceVar x y i) = i := by
  by_cases e : i = x
  · simp [replaceVar,e]
  · simp [replaceVar,e,hi]

/-- Fresh replacement can be reversed by the exact substitution relation
provided the original slot is absent from binders. The additional
condition is needed because the substitution constructor tests both
binder names explicitly. -/
theorem reverse_substitution {x y : Nat} (p : Formula) (h : bound p ≤ y)
    (hb : ¬ Binds x p) : Formula.Substitution y x (instantiate x y p) p := by
  induction p with
  | equal i j =>
    have hi : i ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_max_left ..)) h)
    have hj : j ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_max_right ..)) h)
    have hh := Formula.Substitution.equal (x := y) (y := x)
      (a := replaceVar x y i) (b := replaceVar x y j)
    change Formula.Substitution y x
      (.equal (replaceVar x y i) (replaceVar x y j))
      (.equal (replaceVar y x (replaceVar x y i)) (replaceVar y x (replaceVar x y j))) at hh
    rw [replace_involutive (x := x) hi, replace_involutive (x := x) hj] at hh
    exact hh
  | part i j =>
    have hi : i ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_max_left ..)) h)
    have hj : j ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_max_right ..)) h)
    have hh := Formula.Substitution.part (x := y) (y := x)
      (a := replaceVar x y i) (b := replaceVar x y j)
    change Formula.Substitution y x
      (.part (replaceVar x y i) (replaceVar x y j))
      (.part (replaceVar y x (replaceVar x y i)) (replaceVar y x (replaceVar x y j))) at hh
    rw [replace_involutive (x := x) hi, replace_involutive (x := x) hj] at hh
    exact hh
  | labels i j =>
    have hi : i ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_max_left ..)) h)
    have hj : j ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_max_right ..)) h)
    have hh := Formula.Substitution.labels (x := y) (y := x)
      (a := replaceVar x y i) (b := replaceVar x y j)
    change Formula.Substitution y x
      (.labels (replaceVar x y i) (replaceVar x y j))
      (.labels (replaceVar y x (replaceVar x y i)) (replaceVar y x (replaceVar x y j))) at hh
    rw [replace_involutive (x := x) hi, replace_involutive (x := x) hj] at hh
    exact hh
  | pair i j k =>
    have hi : i ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_max_left ..)) h)
    have hj : j ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))) h)
    have hk : k ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))) h)
    have hh := Formula.Substitution.pair (x := y) (y := x)
        (a := replaceVar x y i) (b := replaceVar x y j) (c := replaceVar x y k)
    change Formula.Substitution y x
      (.pair (replaceVar x y i) (replaceVar x y j) (replaceVar x y k))
      (.pair (replaceVar y x (replaceVar x y i))
        (replaceVar y x (replaceVar x y j)) (replaceVar y x (replaceVar x y k))) at hh
    rw [replace_involutive (x := x) hi, replace_involutive (x := x) hj,
      replace_involutive (x := x) hk] at hh
    exact hh
  | neg p ih =>
    exact .neg (ih (Nat.le_trans (Nat.le_succ _) h) hb)
  | conj p q ihp ihq =>
    exact .conj
      (ihp (Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_succ _) h))
        (fun hi => hb (Or.inl hi)))
      (ihq (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_succ _) h))
        (fun hi => hb (Or.inr hi)))
  | ex i p ih =>
    have hx : i ≠ x := fun e => hb (Or.inl e.symm)
    have hy : i ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
      (Nat.lt_succ_of_le (Nat.le_max_left ..)) h)
    simp only [instantiate, if_neg hx]
    exact .ex hy hx (ih (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_succ _) h))
      (fun hi => hb (Or.inr hi)))

theorem instantiate_not_free {x y : Nat} (p : Formula) (hne : x ≠ y) :
    ¬ (instantiate x y p).Free x := by
  have atom (i : Nat) : x ≠ replaceVar x y i := by
    unfold replaceVar
    split
    · exact hne
    · exact Ne.symm (by assumption)
  induction p with
  | equal i j | part i j | labels i j =>
    exact fun h => h.elim (atom i) (atom j)
  | pair i j k =>
    exact fun h => h.elim (atom i) (fun h => h.elim (atom j) (atom k))
  | neg p ih => exact ih
  | conj p q ihp ihq =>
    exact fun h => h.elim ihp ihq
  | ex i p ih =>
    by_cases e : i = x
    · subst i
      simp [instantiate, Formula.Free]
    · simp [instantiate, Formula.Free, e, ih]

theorem rename_exists {Ax : Formula → Prop} {Γ : List Formula} {x y : Nat} {p : Formula}
    (h : Derives Ax Γ (.ex x p)) (hΓ : ∀ q ∈ Γ, ¬ q.Free x)
    (hxy : x ≠ y) (hy : bound p ≤ y) (hb : ¬ Binds x p) :
    Derives Ax Γ (.ex y (instantiate x y p)) := by
  refine .exElim hΓ (fun hf => instantiate_not_free p hxy hf.2) h ?_
  exact .exIntro (reverse_substitution p hy hb) (.hyp (by simp))

/-- Consistency relative to a finite context in the original calculus. -/
def ContextConsistent (Ax : Formula → Prop) (Γ : List Formula) : Prop :=
  ¬ Derives Ax Γ Formula.falsum

theorem context_decision {Ax : Formula → Prop} {Γ : List Formula}
    (h : ContextConsistent Ax Γ) (p : Formula) :
    ContextConsistent Ax (p :: Γ) ∨ ContextConsistent Ax (.neg p :: Γ) := by
  classical
  by_cases hp : Derives Ax (p :: Γ) Formula.falsum
  · exact Or.inr (fun hn => h (.contradiction (.classicalRule hn) (.negIntro hp)))
  · exact Or.inl hp

/-- The local witness extension in the case where the source binder
is fresh in the context and has no shadowing occurrence in its body. -/
theorem context_witness {Ax : Formula → Prop} {Γ : List Formula} {x y : Nat} {p : Formula}
    (h : ContextConsistent Ax Γ) (he : Derives Ax Γ (.ex x p))
    (hx : ∀ q ∈ Γ, ¬ q.Free x) (hxy : x ≠ y) (hy : bound p ≤ y)
    (hb : ¬ Binds x p) (hy0 : y ≠ 0) (hyΓ : ∀ q ∈ Γ, ¬ q.Free y) :
    ContextConsistent Ax (instantiate x y p :: Γ) := by
  intro hd
  apply h
  exact .exElim hyΓ (by simpa [Formula.falsum, Formula.Free] using hy0)
    (rename_exists he hx hxy hy hb) hd

theorem depth_of_substitution {x y : Nat} {p q : Formula}
    (h : Formula.Substitution x y p q) : depth q = depth p := by
  induction h <;> simp_all [depth]

/-- Each list is a finite approximation containing all formulas
within the preceding bound. -/
def formulas : Nat → List Formula
  | 0 => []
  | n+1 =>
    let ps := formulas n
    let vs := List.range (n+1)
    (vs.flatMap fun i => vs.flatMap fun j =>
      .equal i j :: .part i j :: .labels i j :: vs.map (.pair i j)) ++
    ps.map Formula.neg ++
    (ps.flatMap fun p => ps.map (.conj p)) ++
    (vs.flatMap fun i => ps.map (.ex i))

theorem mem_formulas (p : Formula) (n : Nat) (h : bound p ≤ n) : p ∈ formulas n := by
  induction p generalizing n with
  | equal i j | part i j | labels i j =>
    cases n with
    | zero => simp [bound] at h
    | succ n =>
      have hi : i < n+1 := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left ..)) h
      have hj : j < n+1 := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_right ..)) h
      simp only [formulas, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
      exact Or.inl (Or.inl (Or.inl ⟨i,hi,j,hj,by simp⟩))
  | pair i j k =>
    cases n with
    | zero => simp [bound] at h
    | succ n =>
      have hi : i < n+1 := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left ..)) h
      have hj : j < n+1 := Nat.lt_of_lt_of_le
        (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))) h
      have hk : k < n+1 := Nat.lt_of_lt_of_le
        (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))) h
      simp only [formulas, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
      exact Or.inl (Or.inl (Or.inl ⟨i,hi,j,hj,Or.inr (Or.inr (Or.inr
        (List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩)))⟩))
  | neg p ih =>
    cases n with
    | zero => simp [bound] at h
    | succ n =>
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨p,ih n (Nat.le_of_succ_le_succ h),rfl⟩)))
  | conj p q ihp ihq =>
    cases n with
    | zero => simp [bound] at h
    | succ n =>
      have hmax := Nat.le_of_succ_le_succ h
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨p,ihp n (Nat.le_trans (Nat.le_max_left ..) hmax),
          List.mem_map.mpr ⟨q,ihq n (Nat.le_trans (Nat.le_max_right ..) hmax),rfl⟩⟩))
  | ex i p ih =>
    cases n with
    | zero => simp [bound] at h
    | succ n =>
      have hmax := Nat.le_of_succ_le_succ h
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left ..) hmax)),
          List.mem_map.mpr ⟨p,ih n (Nat.le_trans (Nat.le_max_right ..) hmax),rfl⟩⟩)

/-- The side condition on the reverse step is substantive even for a
replacement that was valid in the forward direction. -/
theorem shadowing_blocks_inverse_substitution :
    let p := Formula.conj (.part 0 1) (.ex 0 (.part 0 0))
    Formula.Substitution 0 2 p (instantiate 0 2 p) ∧
      ¬ Formula.Substitution 2 0 (instantiate 0 2 p) p := by
  dsimp [instantiate, replaceVar]
  constructor
  · exact .conj .part .shadow
  · intro h
    cases h with
    | conj _ hq =>
      cases hq with
      | ex _ h _ => exact h rfl

end Henkin
end Mereology.Paired
