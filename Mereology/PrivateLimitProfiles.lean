import Mereology.OrdinalStages

namespace Mereology.OrdinalStages

universe u v

variable {I : Type u} {U : Type v} {O : OrdinalFrame I}

/-- Data required of the private limit allocation. Its construction from
represented ordinal coding is separate from the recursion equation. -/
structure PrivateLimitStages (U : Type v) (O : OrdinalFrame I) where
  tag : PotentialLabel I U → I
  injective : Function.Injective tag
  above : ∀ q, O.lt q.1 (tag q)
  limit : ∀ q, O.IsLimit (tag q)

variable (C : PayloadCodes I U O) (S : PrivateLimitStages U O)

def PrivateLimitRule (earlier : PotentialLabel I U → Prop) (i : I) (p : U) : Prop :=
  (i = O.zero ∧ p = C.empty) ∨
  (∃ j, i = O.succ j ∧ ∀ q, C.mem q p → q.1 = j ∧ earlier q) ∨
  (∃ q, O.lt (O.succ O.zero) q.1 ∧ earlier q ∧
    i = S.tag q ∧ p = C.pair C.root q) ∨
  (O.IsLimit i ∧ (p = C.empty ∨
    ((∀ q, C.mem q p → earlier q) ∧ C.StrictlyCofinal p i)))

/-- The payload form of the exact nonempty-witness homogeneity axiom. -/
theorem privateLimitRule_homogeneity {earlier : PotentialLabel I U → Prop}
    {i b : I} {p r : U}
    (hp : PrivateLimitRule C S earlier i p) (hr : PrivateLimitRule C S earlier i r)
    (hne : ∃ q, C.mem q p) (hgrade : ∀ q, C.mem q p → q.1 = b) :
    ∀ q, C.mem q r → q.1 = b := by
  rcases hp with ⟨_,rfl⟩ | ⟨j,hi,hj⟩ | ⟨x,hx,_,_,rfl⟩ | ⟨hl,rfl | ⟨_,hcf⟩⟩
  · obtain ⟨q,hq⟩ := hne
    exact (C.mem_empty q hq).elim
  · subst i
    obtain ⟨q,hq⟩ := hne
    have hb : j = b := (hj q hq).1.symm.trans (hgrade q hq)
    intro a ha
    rcases hr with ⟨he,_⟩ | ⟨k,hk,hall⟩ | ⟨x,_,_,he,_⟩ | ⟨hl,_⟩
    · exact (O.succ_ne_zero j he).elim
    · exact (hall a ha).1.trans ((O.succ_injective hk).symm.trans hb)
    · exact (O.succ_not_limit j (he.symm ▸ S.limit x)).elim
    · exact (O.succ_not_limit j hl).elim
  · have hroot := hgrade C.root ((C.mem_pair _ _ _).mpr (Or.inl rfl))
    have htarget := hgrade x ((C.mem_pair _ _ _).mpr (Or.inr rfl))
    exact (O.zero_least _ ((htarget.trans hroot.symm) ▸ hx)).elim
  · obtain ⟨q,hq⟩ := hne
    exact (C.mem_empty q hq).elim
  · obtain ⟨q,hq⟩ := hne
    have hqbelow : O.lt q.1 i := by
      -- Only the nonempty witness's grade is needed. A cofinal
      -- witness supplies a member at an earlier grade.
      obtain ⟨j,hj⟩ := hl.1
      obtain ⟨a,ha,_,hai⟩ := hcf j hj
      exact ((hgrade a ha).trans (hgrade q hq).symm) ▸ hai
    obtain ⟨a,ha,hqa,_⟩ := hcf q.1 hqbelow
    exact (O.irrefl _ (((hgrade a ha).trans (hgrade q hq).symm) ▸ hqa)).elim

/-- A two-member carrier read at a private grade recovers its unique
target. A strictly cofinal payload cannot be such a carrier. -/
theorem privateLimitRule_tag_read {earlier : PotentialLabel I U → Prop}
    {x y : PotentialLabel I U} {p : U}
    (hr : PrivateLimitRule C S earlier (S.tag x) p)
    (hne : y ≠ C.root) (hy : O.lt y.1 (S.tag x))
    (hroot : C.mem C.root p) (hmem : C.mem y p)
    (honly : ∀ q, C.mem q p → q = C.root ∨ q = y) :
    y = x := by
  rcases hr with ⟨he,_⟩ | ⟨j,he,_⟩ | ⟨q,_,_,he,rfl⟩ | ⟨_,he | ⟨_,hc⟩⟩
  · exact (O.limit_not_zero (S.limit x) he).elim
  · exact (O.succ_not_limit j (he ▸ S.limit x)).elim
  · exact ((C.mem_pair _ _ _).mp hmem).resolve_left hne |>.trans (S.injective he).symm
  · exact (C.mem_empty C.root (he ▸ hroot)).elim
  · obtain ⟨q,hq,hlt,_⟩ := hc y.1 hy
    rcases honly q hq with h | h
    · subst q
      exact (O.zero_least y.1 hlt).elim
    · subst q
      exact (O.irrefl y.1 hlt).elim

end Mereology.OrdinalStages
