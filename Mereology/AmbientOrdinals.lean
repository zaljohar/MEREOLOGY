import Mereology.ReverseClassModel

namespace Mereology

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

namespace ClassFormula

def transitiveSpec (x : Variable .set Γ) : ClassFormula Γ :=
  .all .set (.all .set (.imp
    (.conj (.setMem .zero (.succ .zero)) (.setMem (.succ .zero) (.succ (.succ x))))
    (.setMem .zero (.succ (.succ x)))))

def ordinalSpec (x : Variable .set Γ) : ClassFormula Γ :=
  .conj (transitiveSpec x) (.all .set (.all .set (.imp
    (.conj (.setMem .zero (.succ (.succ x)))
      (.setMem (.succ .zero) (.succ (.succ x))))
    (.disj (.setMem .zero (.succ .zero))
      (.disj (.setEq .zero (.succ .zero)) (.setMem (.succ .zero) .zero))))))

def emptySpec (x : Variable .set Γ) : ClassFormula Γ :=
  .all .set (.neg (.setMem .zero (.succ x)))

def successorSpec (x y : Variable .set Γ) : ClassFormula Γ :=
  .all .set (.iff (.setMem .zero (.succ y))
    (.disj (.setMem .zero (.succ x)) (.setEq .zero (.succ x))))

def subsetSpec (x y : Variable .set Γ) : ClassFormula Γ :=
  .all .set (.imp (.setMem .zero (.succ x)) (.setMem .zero (.succ y)))

def inductiveSpec (x : Variable .set Γ) : ClassFormula Γ :=
  .conj (.ex .set (.conj (.setMem .zero (.succ x)) (emptySpec .zero)))
    (.all .set (.imp (.setMem .zero (.succ x))
      (.ex .set (.conj (.setMem .zero (.succ (.succ x)))
        (successorSpec (.succ .zero) .zero)))))

end ClassFormula

namespace TwoSortedModel

abbrev Ordinal (N : TwoSortedModel U Cl) := {x : U // N.OrdinalSet x}

def noParams : N.Valuation [] := fun _ i => nomatch i

abbrev EmptySet (N : TwoSortedModel U Cl) (x : U) := ∀ z, ¬ N.mem z x

abbrev SuccessorSet (N : TwoSortedModel U Cl) (x y : U) :=
  ∀ z, N.mem z y ↔ N.mem z x ∨ z = x

abbrev InductiveSet (N : TwoSortedModel U Cl) (x : U) :=
  (∃ y, N.mem y x ∧ N.EmptySet y) ∧
    ∀ y, N.mem y x → ∃ z, N.mem z x ∧ N.SuccessorSet y z

end TwoSortedModel

namespace ClassFormula

theorem holds_ordinalSpec (x : Variable .set Γ) (v : N.Valuation Γ) :
    (ordinalSpec x).holds N v ↔ N.OrdinalSet (v .set x) := by
  change ((∀ z y, N.mem y z ∧ N.mem z (v .set x) → N.mem y (v .set x)) ∧
    ∀ z y, N.mem y (v .set x) ∧ N.mem z (v .set x) →
      N.mem y z ∨ y = z ∨ N.mem z y) ↔ _
  exact ⟨fun ⟨h,k⟩ => ⟨fun y z a b => h z y ⟨a,b⟩,fun y z a b => k z y ⟨a,b⟩⟩,
    fun ⟨h,k⟩ => ⟨fun z y a => h y z a.1 a.2,fun z y a => k y z a.1 a.2⟩⟩

end ClassFormula

namespace TwoSortedSetAxioms

variable (T : TwoSortedSetAxioms N)
include T

theorem mem_irrefl (x : U) : ¬ N.mem x x := by
  intro h
  obtain ⟨s,hs⟩ := T.pairing x x
  have hx := (hs x).mpr (Or.inl rfl)
  obtain ⟨y,hy,hm⟩ := T.foundation s ⟨x,hx⟩
  have e := ((hs y).mp hy).elim id id
  exact hm x hx (e.symm ▸ h)

theorem mem_asymm {x y : U} (h : N.mem x y) : ¬ N.mem y x := by
  intro h'
  obtain ⟨s,hs⟩ := T.pairing x y
  have hx := (hs x).mpr (Or.inl rfl)
  have hy := (hs y).mpr (Or.inr rfl)
  obtain ⟨z,hz,hm⟩ := T.foundation s ⟨x,hx⟩
  rcases (hs z).mp hz with rfl | rfl
  · exact hm y hy h'
  · exact hm x hx h

theorem successorSet_exists (x : U) : ∃ y, N.SuccessorSet x y := by
  obtain ⟨s,hs⟩ := T.pairing x x
  obtain ⟨p,hp⟩ := T.pairing x s
  obtain ⟨y,hy⟩ := T.union p
  refine ⟨y,fun z => (hy z).trans ?_⟩
  constructor
  · rintro ⟨w,hw,hzw⟩
    rcases (hp w).mp hw with rfl | rfl
    · exact Or.inl hzw
    · exact Or.inr (((hs z).mp hzw).elim id id)
  · rintro (h | rfl)
    · exact ⟨x,(hp x).mpr (Or.inl rfl),h⟩
    · exact ⟨s,(hp s).mpr (Or.inr rfl),(hs z).mpr (Or.inl rfl)⟩

theorem emptySet_unique {x y : U} (hx : N.EmptySet x) (hy : N.EmptySet y) : x = y :=
  T.extensionality x y fun z => ⟨fun h => (hx z h).elim,fun h => (hy z h).elim⟩

theorem successorSet_unique {x y z : U} (hy : N.SuccessorSet x y)
    (hz : N.SuccessorSet x z) : y = z :=
  T.extensionality y z fun a => (hy a).trans (hz a).symm

omit T in
theorem ordinal_empty {x : U} (h : N.EmptySet x) : N.OrdinalSet x :=
  ⟨fun _ z _ hz => (h z hz).elim,fun y _ hy _ => (h y hy).elim⟩

omit T in
theorem ordinal_successor {x y : U} (hx : N.OrdinalSet x) (hy : N.SuccessorSet x y) :
    N.OrdinalSet y := by
  constructor
  · intro a b hab hb
    rcases (hy b).mp hb with h | rfl
    · exact (hy a).mpr (Or.inl (hx.1 a b hab h))
    · exact (hy a).mpr (Or.inl hab)
  · intro a b ha hb
    rcases (hy a).mp ha with h | rfl <;> rcases (hy b).mp hb with h' | rfl
    · exact hx.2 _ _ h h'
    · exact Or.inl h
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl rfl)

private theorem no_three_cycle {a b c : U} (hab : N.mem a b) (hbc : N.mem b c) :
    ¬ N.mem c a := by
  intro hca
  obtain ⟨s,hs⟩ := T.pairing a b
  obtain ⟨t,ht⟩ := T.pairing c c
  obtain ⟨p,hp⟩ := T.pairing s t
  obtain ⟨w,hw⟩ := T.union p
  have ha := (hw a).mpr ⟨s,(hp s).mpr (Or.inl rfl),(hs a).mpr (Or.inl rfl)⟩
  have hb := (hw b).mpr ⟨s,(hp s).mpr (Or.inl rfl),(hs b).mpr (Or.inr rfl)⟩
  have hc := (hw c).mpr ⟨t,(hp t).mpr (Or.inr rfl),(ht c).mpr (Or.inl rfl)⟩
  obtain ⟨z,hz,hm⟩ := T.foundation w ⟨a,ha⟩
  obtain ⟨k,hk,hzk⟩ := (hw z).mp hz
  rcases (hp k).mp hk with rfl | rfl
  · rcases (hs z).mp hzk with rfl | rfl
    · exact hm c hc hca
    · exact hm a ha hab
  · have e := ((ht z).mp hzk).elim id id
    exact hm b hb (e.symm ▸ hbc)

theorem ordinal_member {x y : U} (hx : N.OrdinalSet x) (hy : N.mem y x) :
    N.OrdinalSet y := by
  constructor
  · intro a b hab hby
    have hbx := hx.1 _ _ hby hy
    have hax := hx.1 _ _ hab hbx
    rcases hx.2 a y hax hy with h | rfl | h
    · exact h
    · exact (T.mem_asymm hab hby).elim
    · exact (T.no_three_cycle hab hby h).elim
  · intro a b ha hb
    exact hx.2 _ _ (hx.1 _ _ ha hy) (hx.1 _ _ hb hy)

private theorem ordinal_difference {x y : U} (hx : N.OrdinalSet x) (hy : N.OrdinalSet y)
    (hne : ∃ z, N.mem z x ∧ ¬ N.mem z y) :
    ∃ a, N.mem a x ∧ ¬ N.mem a y ∧
      ∀ z, N.mem z a ↔ N.mem z x ∧ N.mem z y := by
  let f : ClassFormula [.set,.set] := .neg (.setMem .zero (.succ .zero))
  obtain ⟨w,hw⟩ := T.separation f (N.noParams.push (s := .set) y) x
  change ∀ z, N.mem z w ↔ N.mem z x ∧ ¬ N.mem z y at hw
  obtain ⟨z,hz⟩ := hne
  obtain ⟨a,ha,hm⟩ := T.foundation w ⟨z,(hw z).mpr hz⟩
  obtain ⟨hax,hay⟩ := (hw a).mp ha
  refine ⟨a,hax,hay,fun b => ⟨?_,?_⟩⟩
  · intro hb
    have hbx := hx.1 _ _ hb hax
    exact ⟨hbx,Classical.byContradiction fun hby => hm b ((hw b).mpr ⟨hbx,hby⟩) hb⟩
  · rintro ⟨hbx,hby⟩
    rcases hx.2 b a hbx hax with h | rfl | h
    · exact h
    · exact (hay hby).elim
    · exact (hay (hy.1 _ _ h hby)).elim

theorem ordinal_trichotomy {x y : U} (hx : N.OrdinalSet x) (hy : N.OrdinalSet y) :
    N.mem x y ∨ x = y ∨ N.mem y x := by
  classical
  by_cases hxy : ∃ z, N.mem z x ∧ ¬ N.mem z y
  · obtain ⟨a,ha,hna,hs⟩ := T.ordinal_difference hx hy hxy
    by_cases hyx : ∃ z, N.mem z y ∧ ¬ N.mem z x
    · obtain ⟨b,_,hnb,ht⟩ := T.ordinal_difference hy hx hyx
      have e := T.extensionality a b (fun z => (hs z).trans ((and_comm).trans (ht z).symm))
      exact (hnb (e ▸ ha)).elim
    · have e := T.extensionality a y (fun z => (hs z).trans
        ⟨And.right,fun h => ⟨Classical.byContradiction (fun h' => hyx ⟨z,h,h'⟩),h⟩⟩)
      exact Or.inr (Or.inr (e ▸ ha))
  · have hin (z : U) (h : N.mem z x) : N.mem z y :=
      Classical.byContradiction fun h' => hxy ⟨z,h,h'⟩
    by_cases hyx : ∃ z, N.mem z y ∧ ¬ N.mem z x
    · obtain ⟨b,hb,_,ht⟩ := T.ordinal_difference hy hx hyx
      have e := T.extensionality b x (fun z => (ht z).trans ⟨And.right,fun h => ⟨hin z h,h⟩⟩)
      exact Or.inl (e ▸ hb)
    · exact Or.inr (Or.inl (T.extensionality x y fun z =>
        ⟨hin z,fun h => Classical.byContradiction (fun h' => hyx ⟨z,h,h'⟩)⟩))

noncomputable def ordinalZero : N.Ordinal :=
  ⟨Classical.choose T.empty,ordinal_empty (Classical.choose_spec T.empty)⟩

theorem ordinalZero_empty : N.EmptySet (T.ordinalZero).val :=
  Classical.choose_spec T.empty

noncomputable def ordinalSucc (x : N.Ordinal) : N.Ordinal :=
  ⟨Classical.choose (T.successorSet_exists x.val),
    ordinal_successor x.property (Classical.choose_spec (T.successorSet_exists x.val))⟩

theorem ordinalSucc_spec (x : N.Ordinal) : N.SuccessorSet x.val (T.ordinalSucc x).val :=
  Classical.choose_spec (T.successorSet_exists x.val)

private def inEveryInductiveSubset : ClassFormula [.set,.set] :=
  .all .set (.imp (.conj (.subsetSpec .zero (.succ (.succ .zero))) (.inductiveSpec .zero))
    (.setMem (.succ .zero) .zero))

/-- The intersection of all inductive subsets of an inductive set is an
inductive set contained in every inductive set. -/
theorem least_inductive : ∃ w, N.InductiveSet w ∧
    ∀ x, N.InductiveSet x → ∀ y, N.mem y w → N.mem y x := by
  obtain ⟨a,ha⟩ := T.infinity
  obtain ⟨w,hw⟩ := T.separation inEveryInductiveSubset (N.noParams.push (s := .set) a) a
  change ∀ z, N.mem z w ↔ N.mem z a ∧
    ∀ x, (∀ v, N.mem v x → N.mem v a) ∧ N.InductiveSet x → N.mem z x at hw
  have hind : N.InductiveSet w := by
    constructor
    · obtain ⟨e,hea,he⟩ := ha.1
      refine ⟨e,(hw e).mpr ⟨hea,?_⟩,he⟩
      rintro x ⟨_,⟨d,hdx,hd⟩,_⟩
      exact (T.emptySet_unique hd he) ▸ hdx
    · intro y hy
      obtain ⟨hya,hy⟩ := (hw y).mp hy
      obtain ⟨z,hza,hz⟩ := ha.2 y hya
      refine ⟨z,(hw z).mpr ⟨hza,?_⟩,hz⟩
      rintro x h
      obtain ⟨v,hvx,hv⟩ := h.2.2 y (hy x h)
      exact (T.successorSet_unique hv hz) ▸ hvx
  refine ⟨w,hind,?_⟩
  intro x hx y hy
  let meet : ClassFormula [.set,.set] := .setMem .zero (.succ .zero)
  obtain ⟨b,hb⟩ := T.separation meet (N.noParams.push (s := .set) x) a
  change ∀ z, N.mem z b ↔ N.mem z a ∧ N.mem z x at hb
  have hba (z : U) (h : N.mem z b) := ((hb z).mp h).1
  have hib : N.InductiveSet b := by
    constructor
    · obtain ⟨e,hea,he⟩ := ha.1
      obtain ⟨d,hdx,hd⟩ := hx.1
      exact ⟨e,(hb e).mpr ⟨hea,(T.emptySet_unique hd he) ▸ hdx⟩,he⟩
    · intro z hz
      obtain ⟨hza,hzx⟩ := (hb z).mp hz
      obtain ⟨d,hda,hd⟩ := ha.2 z hza
      obtain ⟨e,hex,he⟩ := hx.2 z hzx
      exact ⟨d,(hb d).mpr ⟨hda,(T.successorSet_unique he hd) ▸ hex⟩,hd⟩
  exact ((hb y).mp (((hw y).mp hy).2 b ⟨hba,hib⟩)).2

theorem ordinal_limit_exists : ∃ w, N.OrdinalSet w ∧ N.InductiveSet w := by
  obtain ⟨w,hw,hmin⟩ := T.least_inductive
  let f : ClassFormula [.set,.set] :=
    .conj (.ordinalSpec .zero) (.subsetSpec .zero (.succ .zero))
  obtain ⟨b,hb⟩ := T.separation f (N.noParams.push (s := .set) w) w
  have hs (x : U) : N.mem x b ↔ N.mem x w ∧
      N.OrdinalSet x ∧ (∀ y, N.mem y x → N.mem y w) := by
    exact (hb x).trans (and_congr Iff.rfl (and_congr
      (ClassFormula.holds_ordinalSpec _ _) Iff.rfl))
  have hi : N.InductiveSet b := by
    constructor
    · obtain ⟨e,hew,he⟩ := hw.1
      exact ⟨e,(hs e).mpr ⟨hew,ordinal_empty he,fun z hz => (he z hz).elim⟩,he⟩
    · intro x hx
      obtain ⟨hxw,hord,hsub⟩ := (hs x).mp hx
      obtain ⟨y,hyw,hy⟩ := hw.2 x hxw
      refine ⟨y,(hs y).mpr ⟨hyw,ordinal_successor hord hy,fun z hz => ?_⟩,hy⟩
      rcases (hy z).mp hz with h | rfl
      · exact hsub _ h
      · exact hxw
  refine ⟨w,⟨?_,?_⟩,hw⟩
  · intro x y hxy hy
    exact ((hs y).mp (hmin b hi y hy)).2.2 _ hxy
  · intro x y hx hy
    exact T.ordinal_trichotomy ((hs x).mp (hmin b hi x hx)).2.1
      ((hs y).mp (hmin b hi y hy)).2.1

/-- The ambient ordinals form the recursion order even in an externally
ill-founded model. Infinity provides a nonzero limit in the order. -/
noncomputable def ordinalFrame : OrdinalFrame N.Ordinal where
  lt x y := N.mem x.val y.val
  irrefl x := T.mem_irrefl x.val
  trans {i j k} hj hk := k.property.1 i.val j.val hj hk
  trichotomy x y := (T.ordinal_trichotomy x.property y.property).imp id
    (fun h => h.imp Subtype.ext id)
  zero := T.ordinalZero
  zero_min x := by
    rcases T.ordinal_trichotomy (T.ordinalZero).property x.property with h | e | h
    · exact Or.inr h
    · exact Or.inl (Subtype.ext e.symm)
    · exact (T.ordinalZero_empty x.val h).elim
  succ := T.ordinalSucc
  below_succ x y := (T.ordinalSucc_spec y x.val).trans
    (or_comm.trans (or_congr ⟨Subtype.ext,congrArg Subtype.val⟩ Iff.rfl))
  firstLimit := ⟨Classical.choose T.ordinal_limit_exists,
    (Classical.choose_spec T.ordinal_limit_exists).1⟩
  firstLimit_nonzero := by
    obtain ⟨y,hy,_⟩ := (Classical.choose_spec T.ordinal_limit_exists).2.1
    exact ⟨⟨y,T.ordinal_member (Classical.choose_spec T.ordinal_limit_exists).1 hy⟩,hy⟩
  firstLimit_cofinal := by
    intro x hx
    obtain ⟨y,hy,hs⟩ := (Classical.choose_spec T.ordinal_limit_exists).2.2 x.val hx
    exact ⟨⟨y,ordinal_successor x.property hs⟩,(hs x.val).mpr (Or.inr rfl),hy⟩

noncomputable def ordinalPresentation : OrdinalPresentation N T.ordinalFrame where
  ord := Subtype.val
  mem_ord _ _ := Iff.rfl
  ord_members i x hx := ⟨⟨x,T.ordinal_member i.property hx⟩,rfl⟩

theorem ordinalPresentation_complete (x : U) (hx : N.OrdinalSet x) :
    ∃ i, x = T.ordinalPresentation.ord i := ⟨⟨x,hx⟩,rfl⟩

end TwoSortedSetAxioms
end Mereology
