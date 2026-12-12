import Mereology.PairedCompleteness.Saturation

namespace Mereology.Paired.Henkin

variable (V : ParameterPool) (Ax : Formula → Prop)
variable (initial : SyntacticallyConsistent Ax)
include initial

theorem positive_neg_iff {p : Formula} (hp : Regular V.accepts p) :
    Positive V Ax p.neg ↔ ¬ Positive V Ax p := by
  constructor
  · exact fun hn h => positive_not_both V Ax initial h hn
  · exact fun hn => (positive_decision V Ax hp).resolve_left hn

theorem positive_conj_iff {p q : Formula} (hp : Regular V.accepts p) (hq : Regular V.accepts q) :
    Positive V Ax (.conj p q) ↔ Positive V Ax p ∧ Positive V Ax q := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · apply positive_of_local V Ax initial (qs := [.conj p q]) hp
      · simpa only [List.mem_singleton,forall_eq] using h
      · exact fun _ hΓ => .conjLeft (.hyp (hΓ (.conj p q) (by simp)))
    · apply positive_of_local V Ax initial (qs := [.conj p q]) hq
      · simpa only [List.mem_singleton,forall_eq] using h
      · exact fun _ hΓ => .conjRight (.hyp (hΓ (.conj p q) (by simp)))
  · rintro ⟨h,h'⟩
    apply positive_of_local V Ax initial (qs := [p,q]) (show Regular _ (.conj p q) from ⟨hp,hq⟩)
    · intro f hf
      simp at hf
      exact hf.elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ h')
    · exact fun _ hΓ => .conjIntro (.hyp (hΓ _ (by simp))) (.hyp (hΓ _ (by simp)))

theorem positive_exists_intro {x y : Nat} {p q : Formula}
    (hg : Regular V.accepts (.ex x p)) (h : Formula.Substitution x y p q)
    (hq : Positive V Ax q) : Positive V Ax (.ex x p) := by
  apply positive_of_local V Ax initial (qs := [q]) hg
  · simpa only [List.mem_singleton,forall_eq] using hq
  · exact fun _ hΓ => .exIntro h (.hyp (hΓ _ (by simp)))

theorem positive_axiom {p : Formula} (h : Ax p) (hg : Regular V.accepts p) : Positive V Ax p :=
  positive_of_local V Ax initial (qs := []) hg (by simp) fun _ _ => .axiomRule h

theorem positive_fresh_alias (x : Nat) (hx : ¬ V.accepts x) (a : Nat)
    (ha : V.accepts a) (n : Nat) :
    ∃ y, V.accepts y ∧ n ≤ y ∧ Positive V Ax (.equal a y) := by
  obtain ⟨c,hc,hcn⟩ := V.fresh n
  let p := Formula.conj (.equal x a) (.equal c c)
  have hreg : Regular V.accepts (.ex x p) :=
    ⟨hx, id, ⟨⟨Or.inr (Or.inl rfl), Or.inl ha⟩,Or.inl hc,Or.inl hc⟩⟩
  have hxa : a ≠ x := fun e => hx (e ▸ ha)
  have hxc : c ≠ x := fun e => hx (e ▸ hc)
  have hEx := positive_of_local V Ax initial (qs := []) hreg (by simp) (fun Γ _ => by
    have hsub : Formula.Substitution x a p (.conj (.equal a a) (.equal c c)) := by
      have hsub := Formula.Substitution.conj
        (.equal (x := x) (y := a) (a := x) (b := a))
        (.equal (x := x) (y := a) (a := c) (b := c))
      change Formula.Substitution x a p (.conj
        (.equal (if x = x then a else x) (if a = x then a else a))
        (.equal (if c = x then a else c) (if c = x then a else c))) at hsub
      simpa only [if_pos rfl, if_true,ite_self,if_neg hxc] using hsub
    exact .exIntro hsub (.conjIntro .reflexivity .reflexivity))
  obtain ⟨y,hy,hby,hp⟩ := positive_witness V Ax initial hEx
  have hpy : Positive V Ax (.conj (.equal y a) (.equal c c)) := by
    simpa [p,instantiate,replaceVar,hxa,hxc] using hp
  have q₁ : Regular V.accepts (.equal y a) := ⟨Or.inl hy,Or.inl ha⟩
  have q₂ : Regular V.accepts (.equal c c) := ⟨Or.inl hc,Or.inl hc⟩
  have hya := ((positive_conj_iff V Ax initial q₁ q₂).mp hpy).1
  refine ⟨y,hy,?_ ,?_⟩
  · have hmax : c < bound p :=
      Nat.lt_trans (Nat.lt_succ_of_le (Nat.le_max_left ..))
        (Nat.lt_succ_of_le (Nat.le_max_right ..))
    exact Nat.le_trans hcn (Nat.le_trans (Nat.le_of_lt hmax) hby)
  · by_cases e : a = y
    · subst e
      exact hya
    · apply positive_of_local V Ax initial (qs := [.equal y a])
        (show Regular V.accepts (.equal a y) from ⟨Or.inl ha,Or.inl hy⟩)
      · simpa only [List.mem_singleton,forall_eq] using hya
      · intro Γ hΓ
        have h := Formula.Substitution.equal (x := y) (y := a) (a := a) (b := y)
        change Formula.Substitution y a (.equal a y)
          (.equal (if a = y then a else a) (if y = y then a else y)) at h
        have h₁ : Formula.Substitution y a (.equal a y) (.equal a a) := by
          simpa only [if_neg e,if_pos rfl, if_true] using h
        have hf : Derives Ax (Formula.neg (.equal a y) :: Γ) (.equal y a) :=
          .hyp (List.mem_cons_of_mem _ (hΓ _ (by simp)))
        have hn := Derives.equality (.neg h₁) hf (.hyp (by simp))
        exact .classicalRule (.contradiction .reflexivity hn)

end Mereology.Paired.Henkin
