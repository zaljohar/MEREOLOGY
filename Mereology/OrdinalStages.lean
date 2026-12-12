import Mereology.Language

namespace Mereology

universe u v

/-- The order operations used in the ordinal construction. -/
structure OrdinalFrame (I : Type u) where
  lt : I → I → Prop
  irrefl : ∀ i, ¬ lt i i
  trans : ∀ {i j k}, lt i j → lt j k → lt i k
  trichotomy : ∀ i j, lt i j ∨ i = j ∨ lt j i
  zero : I
  zero_min : ∀ i, i = zero ∨ lt zero i
  succ : I → I
  below_succ : ∀ i j, lt i (succ j) ↔ i = j ∨ lt i j
  firstLimit : I
  firstLimit_nonzero : ∃ i, lt i firstLimit
  firstLimit_cofinal : ∀ i, lt i firstLimit → ∃ j, lt i j ∧ lt j firstLimit

namespace OrdinalFrame

variable {I : Type u} (O : OrdinalFrame I)

def IsLimit (i : I) : Prop :=
  (∃ j, O.lt j i) ∧ ∀ j, O.lt j i → ∃ k, O.lt j k ∧ O.lt k i

theorem asymm {i j : I} (h : O.lt i j) : ¬ O.lt j i :=
  fun h' => O.irrefl i (O.trans h h')

theorem zero_least (i : I) : ¬ O.lt i O.zero := by
  intro h
  rcases O.zero_min i with rfl | hl
  · exact O.irrefl _ h
  · exact O.asymm hl h

theorem lt_succ (i : I) : O.lt i (O.succ i) := (O.below_succ i i).mpr (Or.inl rfl)

theorem succ_ne_zero (i : I) : O.succ i ≠ O.zero := by
  intro e
  exact O.zero_least i (e ▸ O.lt_succ i)

theorem succ_injective : ∀ {i j}, O.succ i = O.succ j → i = j := by
  intro i j h
  rcases (O.below_succ i j).mp (h ▸ O.lt_succ i) with hij | hij
  · exact hij
  · rcases (O.below_succ j i).mp (h.symm ▸ O.lt_succ j) with rfl | hji
    · exact (O.irrefl _ hij).elim
    · exact (O.asymm hij hji).elim

theorem succ_not_limit (i : I) : ¬ O.IsLimit (O.succ i) := by
  rintro ⟨_, h⟩
  obtain ⟨j,hij,hjs⟩ := h i (O.lt_succ i)
  rcases (O.below_succ j i).mp hjs with rfl | hji
  · exact O.irrefl _ hij
  · exact O.asymm hij hji

theorem limit_not_zero {i : I} (h : O.IsLimit i) : i ≠ O.zero := by
  rintro rfl
  obtain ⟨j,hj⟩ := h.1
  exact O.zero_least j hj

theorem firstLimit_limit : O.IsLimit O.firstLimit :=
  ⟨O.firstLimit_nonzero,O.firstLimit_cofinal⟩

/-- Every point of the ordinal order is zero, a successor, or a nonzero limit. -/
theorem zero_or_succ_or_limit (i : I) : i = O.zero ∨ (∃ j, i = O.succ j) ∨ O.IsLimit i := by
  classical
  rcases O.zero_min i with rfl | hzero
  · exact Or.inl rfl
  by_cases greatest : ∃ j, O.lt j i ∧ ∀ k, O.lt k i → k = j ∨ O.lt k j
  · obtain ⟨j,hji,hj⟩ := greatest
    refine Or.inr (Or.inl ⟨j,?_⟩)
    rcases O.trichotomy (O.succ j) i with hj' | e | hj'
    · rcases hj (O.succ j) hj' with e | hs
      · exact (O.irrefl j (Eq.mp (congrArg (O.lt j) e) (O.lt_succ j))).elim
      · exact (O.asymm (O.lt_succ j) hs).elim
    · exact e.symm
    · rcases (O.below_succ i j).mp hj' with rfl | hi
      · exact (O.irrefl _ hji).elim
      · exact (O.asymm hji hi).elim
  · refine Or.inr (Or.inr ⟨⟨O.zero,hzero⟩,?_⟩)
    intro j hj
    apply Classical.byContradiction
    intro h
    apply greatest
    refine ⟨j,hj,?_⟩
    intro k hk
    rcases O.trichotomy k j with hkj | e | hjk
    · exact Or.inr hkj
    · exact Or.inl e
    · exact (h ⟨k,hjk,hk⟩).elim

end OrdinalFrame

/-- A potential label is its grade and a code for its payload. -/
abbrev PotentialLabel (I : Type u) (U : Type v) := I × U

/-- The small payloads of the ambient universe used in the ordinal recursion.
Membership specifies which potential labels a payload contains. -/
structure PayloadCodes (I : Type u) (U : Type v) (O : OrdinalFrame I) where
  mem : PotentialLabel I U → U → Prop
  ext : ∀ {p q}, (∀ b, mem b p ↔ mem b q) → p = q
  empty : U
  mem_empty : ∀ b, ¬ mem b empty
  single : PotentialLabel I U → U
  mem_single : ∀ a b, mem a (single b) ↔ a = b
  pair : PotentialLabel I U → PotentialLabel I U → U
  mem_pair : ∀ a b c, mem a (pair b c) ↔ a = b ∨ a = c
  emptyProfilesBelow : I → U
  mem_emptyProfilesBelow : ∀ q i, mem q (emptyProfilesBelow i) ↔ O.lt q.1 i ∧ q.2 = empty

/-- Private stages are assigned before the hierarchy is built. -/
structure PrivateStages {I : Type u} (U : Type v) (O : OrdinalFrame I) where
  tag : PotentialLabel I U → I
  injective : ∀ {a b}, tag a = tag b → a = b
  above : ∀ a, O.lt a.1 (tag a)
  enabled : Bool := true

namespace PrivateStages

variable {I : Type u} {U : Type v} (O : OrdinalFrame I)

/-- Apply the successor operation to a strictly spaced ordinal enumeration.
The reverse construction uses multiplication by omega for the spacing. -/
def ofEnumeration (j : PotentialLabel I U → I)
    (hJ : ∀ {a b}, j a = j b → a = b)
    (hRank : ∀ q, q.1 = j q ∨ O.lt q.1 (j q))
    (spread : I → I) (hSpread : ∀ {a b}, spread a = spread b → a = b)
    (hAbove : ∀ a, O.lt a (spread a)) : PrivateStages U O where
  tag := fun q => O.succ (spread (j q))
  injective := fun h => hJ (hSpread (O.succ_injective h))
  above := fun q => O.trans ((hRank q).elim (fun e => e.symm ▸ hAbove (j q))
      (fun h => O.trans h (hAbove (j q)))) (O.lt_succ _)

end PrivateStages

namespace PrivateStages

/-- The legacy naming selector needs tags whose carriers have successor grade. -/
def SuccessorTags {I : Type u} {U : Type v} {O : OrdinalFrame I}
    (S : PrivateStages U O) : Prop :=
  ∀ q, ∃ i, S.tag q = O.succ i

def Eligible {I : Type u} {U : Type v} {O : OrdinalFrame I}
    (S : PrivateStages U O) (q : PotentialLabel I U) : Prop :=
  S.enabled = true ∧ O.lt (O.succ O.zero) q.1

end PrivateStages

namespace PayloadCodes

variable {I : Type u} {U : Type v} {O : OrdinalFrame I}
variable (C : PayloadCodes I U O)

abbrev root : PotentialLabel I U := (O.zero,C.empty)

def StrictlyCofinal (p : U) (i : I) : Prop :=
  ∀ j, O.lt j i → ∃ q, C.mem q p ∧ O.lt j q.1 ∧ O.lt q.1 i

end PayloadCodes

namespace OrdinalStages

variable {I : Type u} {U : Type v} {O : OrdinalFrame I}
variable (C : PayloadCodes I U O) (S : PrivateStages U O)

/-- The four clauses of the successor and limit construction, relative
to a predicate for the labels available at earlier stages. -/
def Rule (earlier : PotentialLabel I U → Prop) (i : I) (p : U) : Prop :=
  (i = O.zero ∧ p = C.empty) ∨
  (∃ j, i = O.succ j ∧ ∀ q, C.mem q p → q.1 = j ∧ earlier q) ∨
  (∃ q, S.Eligible q ∧ earlier q ∧ i = S.tag q ∧ p = C.pair C.root q) ∨
  (O.IsLimit i ∧ (p = C.empty ∨
    ((∀ q, C.mem q p → earlier q) ∧ C.StrictlyCofinal p i)))

/-- A hierarchy specified by its ordinal recursion equation. It can be
obtained by external well-founded recursion or by coded initial histories. -/
structure Hierarchy where
  admitted : PotentialLabel I U → Prop
  equation : ∀ q, admitted q ↔ Rule C S (fun b => O.lt b.1 q.1 ∧ admitted b) q.1 q.2

/-- The direct recursion for an externally well-founded presentation of
the grades. Every recursive call is to a strictly earlier grade. -/
noncomputable def stage (w : WellFounded O.lt) (i : I) : U → Prop :=
  w.fix (C := fun _ => U → Prop) (fun j prev p =>
    Rule C S (fun q => ∃ h : O.lt q.1 j, prev q.1 h q.2) j p) i

theorem stage_equation (w : WellFounded O.lt) (i : I) (p : U) :
    stage C S w i p ↔ Rule C S (fun q => O.lt q.1 i ∧ stage C S w q.1 q.2) i p := by
  unfold stage
  rw [WellFounded.fix_eq]
  have h : (fun q : PotentialLabel I U =>
      ∃ h : O.lt q.1 i, stage C S w q.1 q.2) =
      fun q => O.lt q.1 i ∧ stage C S w q.1 q.2 :=
    funext fun _ => propext ⟨fun ⟨h,ha⟩ => ⟨h,ha⟩,fun ⟨h,ha⟩ => ⟨h,ha⟩⟩
  change Rule C S (fun q => ∃ h : O.lt q.1 i, stage C S w q.1 q.2) i p ↔ _
  rw [h]
  rfl

noncomputable def wellFoundedHierarchy (w : WellFounded O.lt) : Hierarchy C S where
  admitted q := stage C S w q.1 q.2
  equation q := stage_equation C S w q.1 q.2

namespace Hierarchy

variable {C S} (H : Hierarchy C S)

theorem stage_iff (i : I) (p : U) :
    H.admitted (i,p) ↔ Rule C S (fun b => O.lt b.1 i ∧ H.admitted b) i p :=
  H.equation (i,p)

theorem admitted_root_iff (p : U) : H.admitted (O.zero,p) ↔ p = C.empty := by
  refine (H.stage_iff _ _).trans ⟨?_,fun h => Or.inl ⟨rfl,h⟩⟩
  rintro (⟨_,h⟩ | ⟨j,h,_⟩ | ⟨q,_,⟨h,_⟩,_,_⟩ | ⟨h,_⟩)
  · exact h
  · exact (O.succ_ne_zero j h.symm).elim
  · exact (O.zero_least q.1 h).elim
  · exact (O.limit_not_zero h rfl).elim

theorem admitted_empty (i : I) : H.admitted (i,C.empty) := by
  apply (H.stage_iff _ _).mpr
  rcases O.zero_or_succ_or_limit i with e | ⟨j,e⟩ | hl
  · exact Or.inl ⟨e,rfl⟩
  · exact Or.inr (Or.inl ⟨j,e,fun q h => (C.mem_empty q h).elim⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hl,Or.inl rfl⟩))

theorem admitted_successor {p : U} {j : I}
    (h : ∀ q, C.mem q p → q.1 = j ∧ H.admitted q) :
    H.admitted (O.succ j,p) := by
  apply (H.stage_iff _ _).mpr
  refine Or.inr (Or.inl ⟨j,rfl,?_⟩)
  intro q hq
  obtain ⟨eq,ha⟩ := h q hq
  exact ⟨eq,eq.symm ▸ O.lt_succ j,ha⟩

theorem admitted_limit {p : U} {i : I} (hi : O.IsLimit i)
    (h : ∀ q, C.mem q p → O.lt q.1 i ∧ H.admitted q)
    (hc : C.StrictlyCofinal p i) : H.admitted (i,p) :=
  (H.stage_iff _ _).mpr (Or.inr (Or.inr (Or.inr ⟨hi,Or.inr ⟨h,hc⟩⟩)))

theorem admitted_tag {q : PotentialLabel I U}
    (hq : H.admitted q) (hhigh : S.Eligible q) :
    H.admitted (S.tag q,C.pair C.root q) :=
  (H.stage_iff _ _).mpr (Or.inr (Or.inr
    (Or.inl ⟨q,hhigh,⟨S.above q,hq⟩,rfl,rfl⟩)))

theorem member_earlier {a b : PotentialLabel I U}
    (ha : H.admitted a) (hb : C.mem b a.2) :
    O.lt b.1 a.1 ∧ H.admitted b := by
  rcases (H.equation a).mp ha with
    ⟨_,ep⟩ | ⟨j,_,h⟩ | ⟨q,hhigh,hq,et,ep⟩ | ⟨_,ep | ⟨h,_⟩⟩
  · exact (C.mem_empty b (ep ▸ hb)).elim
  · exact (h b hb).2
  · rcases (C.mem_pair b C.root q).mp (ep ▸ hb) with e | rfl
    · have hzq : O.lt O.zero q.1 :=
        O.trans (O.lt_succ O.zero) hhigh.2
      have hza : O.lt O.zero a.1 := O.trans hzq hq.1
      exact ⟨e.symm ▸ hza,e.symm ▸ H.admitted_empty O.zero⟩
    · exact hq
  · exact (C.mem_empty b (ep ▸ hb)).elim
  · exact h b hb

theorem admitted_first_successor {p : U} (hp : H.admitted (O.succ O.zero,p)) :
    ∀ q, C.mem q p → q = C.root := by
  intro q hq
  obtain ⟨hlt,ha⟩ := H.member_earlier hp hq
  have he := ((O.below_succ q.1 O.zero).mp hlt).resolve_right (O.zero_least q.1)
  have hp' : H.admitted (O.zero,q.2) := by
    have h : (O.zero,q.2) = q := Prod.ext he.symm rfl
    exact h.symm ▸ ha
  exact Prod.ext he ((H.admitted_root_iff _).mp hp')

theorem tag_stage_mixed (hSucc : S.SuccessorTags) {q a : PotentialLabel I U}
    (ha : H.admitted a) (hTag : a.1 = S.tag q)
    (hMix : ∃ b c, C.mem b a.2 ∧ C.mem c a.2 ∧ b.1 ≠ c.1) :
    a.2 = C.pair C.root q := by
  rcases (H.equation a).mp ha with
    ⟨e,_⟩ | ⟨j,_,h⟩ | ⟨p,_,_,et,ep⟩ | ⟨hl,_⟩
  · obtain ⟨j,hj⟩ := hSucc q
    exact (O.succ_ne_zero j (hj.symm.trans (hTag.symm.trans e))).elim
  · obtain ⟨b,c,hb,hc,hne⟩ := hMix
    exact (hne ((h b hb).1.trans (h c hc).1.symm)).elim
  · exact (S.injective (et.symm.trans hTag)) ▸ ep
  · obtain ⟨j,hj⟩ := hSucc q
    exact (O.succ_not_limit j ((hTag.trans hj) ▸ hl)).elim

/-- The recursion equation determines the hierarchy uniquely whenever
the presentation of the grades is externally well founded. -/
theorem agrees (H' : Hierarchy C S) (w : WellFounded O.lt) (q : PotentialLabel I U) :
    H.admitted q ↔ H'.admitted q := by
  obtain ⟨i,p⟩ := q
  induction i using w.induction generalizing p with
  | h i ih =>
    have e : (fun q => O.lt q.1 i ∧ H.admitted q) =
        fun q => O.lt q.1 i ∧ H'.admitted q := by
      funext q
      apply propext
      exact ⟨fun ⟨h,hq⟩ => ⟨h,(ih q.1 h q.2).mp hq⟩,
        fun ⟨h,hq⟩ => ⟨h,(ih q.1 h q.2).mpr hq⟩⟩
    rw [H.stage_iff,H'.stage_iff,e]

end Hierarchy
end OrdinalStages
end Mereology
