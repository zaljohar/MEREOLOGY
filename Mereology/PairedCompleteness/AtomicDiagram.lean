import Mereology.PairedCompleteness.Saturation
namespace Mereology.Paired.Henkin

variable (V : ParameterPool) (Ax : Formula → Prop)

private theorem bound_in_context {Γ : List Formula} {f : Formula} (h : f ∈ Γ) :
    bound f ≤ (Γ.map bound).foldr Nat.max 0 := by
  induction Γ with
  | nil => simp at h
  | cons q Γ ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih hm) (Nat.le_max_right ..)

private theorem eq_left_sub (x y z : Nat) (h : x ≠ z) :
    Formula.Substitution x y (.equal x z) (.equal y z) := by
  have hh := Formula.Substitution.equal (x := x) (y := y) (a := x) (b := z)
  change Formula.Substitution x y (.equal x z)
    (.equal (if x = x then y else x) (if z = x then y else z)) at hh
  simpa only [if_pos rfl, if_true, if_neg (Ne.symm h)] using hh

private theorem eq_right_sub (x y z : Nat) (h : x ≠ z) :
    Formula.Substitution x y (.equal z x) (.equal z y) := by
  have hh := Formula.Substitution.equal (x := x) (y := y) (a := z) (b := x)
  change Formula.Substitution x y (.equal z x)
    (.equal (if z = x then y else z) (if x = x then y else x)) at hh
  simpa only [if_pos rfl, if_true, if_neg (Ne.symm h)] using hh

/-- Isolate one occurrence with a fresh existential binder before
transport. This permits equality transport even when two positions
share the same original name. -/
private theorem positive_change (initial : SyntacticallyConsistent Ax)
    {a b : Nat} {f : Nat → Formula} (lower : Nat)
    (hs : ∀ x y, lower ≤ x → Formula.Substitution x y (f x) (f y))
    (hreg : Regular V.accepts (f b))
    (he : Positive V Ax (.equal a b)) (hp : Positive V Ax (f a)) :
    Positive V Ax (f b) := by
  apply positive_of_local V Ax initial (qs := [.equal a b,f a]) hreg
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    exact hq.elim (fun e => e.symm ▸ he) (fun e => e.symm ▸ hp)
  · intro Γ h
    let z := 1 + lower + a + b + bound (f b) + (Γ.map bound).foldr Nat.max 0
    have hzLower : lower ≤ z := by dsimp [z]; omega
    have hza : z ≠ a := by dsimp [z]; omega
    have hzb : z ≠ b := by dsimp [z]; omega
    have hFresh (g : Formula) (hg : g ∈ Γ) : ¬ g.Free z := by
      intro hz
      have hb := bound_in_context hg
      have hf := lt_bound_of_free hz
      dsimp [z] at hf
      omega
    have hF : ¬ (f b).Free z := by
      intro hz
      have hf := lt_bound_of_free hz
      dsimp [z] at hf
      omega
    apply Derives.exElim (i := z) (p := .conj (.equal z a) (f z)) hFresh hF
    · exact .exIntro (.conj (eq_left_sub z a a hza) (hs z a hzLower))
        (.conjIntro .reflexivity (.hyp (h _ (by simp))))
    · have hc : Derives Ax (.conj (.equal z a) (f z) :: Γ) (.conj (.equal z a) (f z)) :=
        .hyp (by simp)
      have he' : Derives Ax (.conj (.equal z a) (f z) :: Γ) (.equal a b) :=
        .hyp (List.mem_cons_of_mem _ (h _ (by simp)))
      have hzb' := Derives.equality (eq_right_sub a b z hza.symm) he' (.conjLeft hc)
      exact .equality (hs z b hzLower) hzb' (.conjRight hc)

theorem positive_eq_refl (initial : SyntacticallyConsistent Ax) (a : Nat) (ha : V.accepts a) :
    Positive V Ax (.equal a a) :=
  positive_of_local V Ax initial (qs := []) ⟨Or.inl ha,Or.inl ha⟩ (by simp)
    (fun _ _ => .reflexivity)

theorem positive_eq_symm (initial : SyntacticallyConsistent Ax) {a b : Nat}
    (ha : V.accepts a) (hb : V.accepts b) (h : Positive V Ax (.equal a b)) :
    Positive V Ax (.equal b a) :=
  positive_change V Ax initial (a := a) (b := b) (f := fun x => .equal x a) (a + 1)
    (fun x y h => eq_left_sub x y a (by omega)) ⟨Or.inl hb,Or.inl ha⟩
    h (positive_eq_refl V Ax initial a ha)

theorem positive_eq_trans (initial : SyntacticallyConsistent Ax) {a b c : Nat}
    (ha : V.accepts a) (hc : V.accepts c)
    (hab : Positive V Ax (.equal a b)) (hbc : Positive V Ax (.equal b c)) :
    Positive V Ax (.equal a c) :=
  positive_change V Ax initial (a := b) (b := c) (f := fun x => .equal a x) (a + 1)
    (fun x y h => eq_right_sub x y a (by omega)) ⟨Or.inl ha,Or.inl hc⟩ hbc hab

private inductive BinaryAtom where
  | part
  | labels

private def BinaryAtom.formula : BinaryAtom → Nat → Nat → Formula
  | .part => .part
  | .labels => .labels

private theorem BinaryAtom.regular (R : BinaryAtom) {x y : Nat}
    (hx : V.accepts x) (hy : V.accepts y) : Regular V.accepts (R.formula x y) := by
  cases R <;> exact ⟨Or.inl hx,Or.inl hy⟩

private theorem BinaryAtom.left_sub (R : BinaryAtom) (x y z : Nat) (h : x ≠ z) :
    Formula.Substitution x y (R.formula x z) (R.formula y z) := by
  have hs : Formula.Substitution x y (R.formula x z)
      (R.formula (if x = x then y else x) (if z = x then y else z)) := by
    cases R
    · exact Formula.Substitution.part
    · exact Formula.Substitution.labels
  simpa only [if_pos rfl, if_true, if_neg (Ne.symm h)] using hs

private theorem BinaryAtom.right_sub (R : BinaryAtom) (x y z : Nat) (h : x ≠ z) :
    Formula.Substitution x y (R.formula z x) (R.formula z y) := by
  have hs : Formula.Substitution x y (R.formula z x)
      (R.formula (if z = x then y else z) (if x = x then y else x)) := by
    cases R
    · exact Formula.Substitution.part
    · exact Formula.Substitution.labels
  simpa only [if_pos rfl, if_true, if_neg (Ne.symm h)] using hs

private theorem positive_binary_transport (initial : SyntacticallyConsistent Ax)
    (R : BinaryAtom) {a b c d : Nat} (hb : V.accepts b) (hc : V.accepts c) (hd : V.accepts d)
    (he : Positive V Ax (.equal a b)) (hf : Positive V Ax (.equal c d))
    (hp : Positive V Ax (R.formula a c)) : Positive V Ax (R.formula b d) := by
  have step := positive_change V Ax initial (a := a) (b := b)
    (f := fun x => R.formula x c) (c + 1) (fun x y h => R.left_sub x y c (by omega))
    (R.regular V hb hc) he hp
  exact positive_change V Ax initial (a := c) (b := d) (f := R.formula b) (b + 1)
    (fun x y h => R.right_sub x y b (by omega)) (R.regular V hb hd) hf step

private theorem positive_binary_congr (initial : SyntacticallyConsistent Ax)
    (R : BinaryAtom) {a b c d : Nat} (ha : V.accepts a) (hb : V.accepts b)
    (hc : V.accepts c) (hd : V.accepts d)
    (he : Positive V Ax (.equal a b)) (hf : Positive V Ax (.equal c d)) :
      Positive V Ax (R.formula a c) ↔ Positive V Ax (R.formula b d) :=
  ⟨positive_binary_transport V Ax initial R hb hc hd he hf,
    positive_binary_transport V Ax initial R ha hd hc
      (positive_eq_symm V Ax initial ha hb he) (positive_eq_symm V Ax initial hc hd hf)⟩

theorem positive_part_congr (initial : SyntacticallyConsistent Ax)
    {a b c d : Nat} (ha : V.accepts a) (hb : V.accepts b) (hc : V.accepts c) (hd : V.accepts d)
    (he : Positive V Ax (.equal a b)) (hf : Positive V Ax (.equal c d)) :
      Positive V Ax (.part a c) ↔ Positive V Ax (.part b d) :=
  positive_binary_congr V Ax initial .part ha hb hc hd he hf

theorem positive_labels_congr (initial : SyntacticallyConsistent Ax)
    {a b c d : Nat} (ha : V.accepts a) (hb : V.accepts b) (hc : V.accepts c) (hd : V.accepts d)
    (he : Positive V Ax (.equal a b)) (hf : Positive V Ax (.equal c d)) :
      Positive V Ax (.labels a c) ↔ Positive V Ax (.labels b d) :=
  positive_binary_congr V Ax initial .labels ha hb hc hd he hf

private theorem pair_first_sub (x y u v : Nat) (hu : x ≠ u) (hv : x ≠ v) :
    Formula.Substitution x y (.pair x u v) (.pair y u v) := by
  have hs : Formula.Substitution x y (.pair x u v)
      (.pair (if x = x then y else x) (if u = x then y else u) (if v = x then y else v)) := Formula.Substitution.pair
  simpa only [if_pos rfl, if_true, if_neg (Ne.symm hu), if_neg (Ne.symm hv)] using hs

private theorem pair_second_sub (x y u v : Nat) (hu : x ≠ u) (hv : x ≠ v) :
    Formula.Substitution x y (.pair u x v) (.pair u y v) := by
  have hs : Formula.Substitution x y (.pair u x v)
      (.pair (if u = x then y else u) (if x = x then y else x) (if v = x then y else v)) := Formula.Substitution.pair
  simpa only [if_pos rfl, if_true, if_neg (Ne.symm hu), if_neg (Ne.symm hv)] using hs

private theorem pair_third_sub (x y u v : Nat) (hu : x ≠ u) (hv : x ≠ v) :
    Formula.Substitution x y (.pair u v x) (.pair u v y) := by
  have hs : Formula.Substitution x y (.pair u v x)
      (.pair (if u = x then y else u) (if v = x then y else v) (if x = x then y else x)) := Formula.Substitution.pair
  simpa only [if_pos rfl, if_true, if_neg (Ne.symm hu), if_neg (Ne.symm hv)] using hs

private theorem positive_pair_transport (initial : SyntacticallyConsistent Ax)
    {a b c d e f : Nat} (hb : V.accepts b) (hc : V.accepts c) (hd : V.accepts d)
    (he : V.accepts e) (hf : V.accepts f)
    (hab : Positive V Ax (.equal a b)) (hcd : Positive V Ax (.equal c d))
    (hef : Positive V Ax (.equal e f)) (h : Positive V Ax (.pair a c e)) :
    Positive V Ax (.pair b d f) := by
  have h₁ := positive_change V Ax initial (a := a) (b := b) (f := fun x => .pair x c e)
    (c + e + 1) (fun x y h => pair_first_sub x y c e (by omega) (by omega))
    ⟨Or.inl hb,Or.inl hc,Or.inl he⟩ hab h
  have h₂ := positive_change V Ax initial (a := c) (b := d) (f := fun x => .pair b x e)
    (b + e + 1) (fun x y h => pair_second_sub x y b e (by omega) (by omega))
    ⟨Or.inl hb,Or.inl hd,Or.inl he⟩ hcd h₁
  exact positive_change V Ax initial (a := e) (b := f) (f := fun x => .pair b d x)
    (b + d + 1) (fun x y h => pair_third_sub x y b d (by omega) (by omega))
    ⟨Or.inl hb,Or.inl hd,Or.inl hf⟩ hef h₂

theorem positive_pair_congr (initial : SyntacticallyConsistent Ax)
    {a b c d e f : Nat} (ha : V.accepts a) (hb : V.accepts b)
    (hc : V.accepts c) (hd : V.accepts d) (he : V.accepts e) (hf : V.accepts f)
    (hab : Positive V Ax (.equal a b)) (hcd : Positive V Ax (.equal c d))
    (hef : Positive V Ax (.equal e f)) :
      Positive V Ax (.pair a c e) ↔ Positive V Ax (.pair b d f) :=
  ⟨positive_pair_transport V Ax initial hb hc hd he hf hab hcd hef,
    positive_pair_transport V Ax initial ha hd hc hf he
      (positive_eq_symm V Ax initial ha hb hab) (positive_eq_symm V Ax initial hc hd hcd)
      (positive_eq_symm V Ax initial he hf hef)⟩

end Mereology.Paired.Henkin
