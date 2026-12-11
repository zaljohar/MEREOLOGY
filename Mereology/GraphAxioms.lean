import Mereology.GraphQuotient

namespace Mereology

universe u
variable {D S C : Type u} {M : LanguageStructure D}

/-- ZF in the set sort, together with extensional classes and full
two-sorted comprehension and replacement. -/
structure TwoSortedSetAxioms (N : TwoSortedModel S C) : Prop where
  empty : ∃ x, ∀ z, ¬ N.mem z x
  extensionality : ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y
  pairing : ∀ x y, ∃ z, ∀ a, N.mem a z ↔ a = x ∨ a = y
  union : ∀ x, ∃ y, ∀ z, N.mem z y ↔ ∃ w, N.mem w x ∧ N.mem z w
  power : ∀ x, ∃ y, ∀ z, N.mem z y ↔ ∀ w, N.mem w z → N.mem w x
  infinity : ∃ x, (∃ y, N.mem y x ∧ ∀ z, ¬ N.mem z y) ∧
    ∀ y, N.mem y x → ∃ z, N.mem z x ∧ ∀ w, N.mem w z ↔ N.mem w y ∨ w = y
  foundation : ∀ x, (∃ y, N.mem y x) → ∃ y, N.mem y x ∧
    ∀ z, N.mem z x → ¬ N.mem z y
  classExtensionality : ∀ a b, (∀ x, N.inClass x a ↔ N.inClass x b) → a = b
  comprehension : ∀ {Γ} (p : ClassFormula (.set :: Γ)) (V : N.Valuation Γ),
    ∃ c, ∀ x, N.inClass x c ↔ p.holds N (V.push (s := .set) x)
  separation : ∀ {Γ} (p : ClassFormula (.set :: Γ)) (V : N.Valuation Γ) (X : S),
    ∃ Y, ∀ x, N.mem x Y ↔ N.mem x X ∧ p.holds N (V.push (s := .set) x)
  replacement : ∀ {Γ} (p : ClassFormula (.set :: .set :: Γ)) (V : N.Valuation Γ) (X : S),
    (∀ x, N.mem x X → ∃ y, p.holds N ((V.push (s := .set) y).push (s := .set) x)) →
    (∀ x y z, N.mem x X →
      p.holds N ((V.push (s := .set) y).push (s := .set) x) →
      p.holds N ((V.push (s := .set) z).push (s := .set) x) → y = z) →
    ∃ Y, ∀ y, N.mem y Y ↔
      ∃ x, N.mem x X ∧ p.holds N ((V.push (s := .set) y).push (s := .set) x)

namespace TwoSortedSetAxioms

private def singletonSpec (a x : Variable .set Γ) : ClassFormula Γ :=
  .all .set (.iff (.setMem .zero (.succ a)) (.setEq .zero (.succ x)))

private def unorderedPairSpec (a x y : Variable .set Γ) : ClassFormula Γ :=
  .all .set (.iff (.setMem .zero (.succ a))
    (.disj (.setEq .zero (.succ x)) (.setEq .zero (.succ y))))

def orderedPairSpec (a x y : Variable .set Γ) : ClassFormula Γ :=
  .all .set (.iff (.setMem .zero (.succ a))
    (.disj (singletonSpec .zero (.succ x)) (unorderedPairSpec .zero (.succ x) (.succ y))))

private def classRelationSpec : ClassFormula [.set,.set,.class] :=
  .ex .set (.conj
    (orderedPairSpec .zero (.succ .zero) (.succ (.succ .zero)))
    (.classMem .zero (.succ (.succ (.succ .zero)))))

private def classParameter {N : TwoSortedModel S C} (F : C) : N.Valuation [.class] := by
  intro s i
  cases i with
  | zero => exact F
  | succ j => cases j

/-- Read a class of Kuratowski ordered pairs as a binary relation. -/
def ClassRelation (N : TwoSortedModel S C) (F : C) (x y : S) : Prop :=
  ∃ p, (∀ z, N.mem z p ↔ (∀ u, N.mem u z ↔ u = x) ∨
    (∀ u, N.mem u z ↔ u = x ∨ u = y)) ∧ N.inClass p F

/-- Ordinary class replacement follows from the verified interpreted
replacement schema, by using a class parameter for the function graph. -/
theorem classReplacement {N : TwoSortedModel S C} (H : TwoSortedSetAxioms N)
    (F : C) (A : S)
    (hTotal : ∀ x, N.mem x A → ∃ y, ClassRelation N F x y)
    (hUnique : ∀ x y z, N.mem x A → ClassRelation N F x y → ClassRelation N F x z → y = z) :
    ∃ B, ∀ y, N.mem y B ↔ ∃ x, N.mem x A ∧ ClassRelation N F x y :=
  H.replacement classRelationSpec (classParameter F) A hTotal hUnique

end TwoSortedSetAxioms

namespace Core
variable (T : Core M) {d : D}
include T

theorem quotient_empty (hd : M.Empty d) :
    ∃ x : T.Sets hd, ∀ z, ¬ (T.quotientModel hd).mem z x := by
  obtain ⟨hg,he⟩ := T.graph_empty hd
  obtain ⟨q,hq⟩ := T.graph_name_exists hd hg
  refine ⟨T.mkSet hd q ⟨d,d,d,hq⟩,?_⟩
  intro z
  induction z using Quotient.inductionOn with
  | h s =>
    obtain ⟨a,e,x,hs⟩ := s.property
    exact fun h => he a e x ((T.member_named_iff hs hq).mp h)

theorem quotient_extensionality (hd : M.Empty d) (x y : T.Sets hd)
    (H : ∀ z, (T.quotientModel hd).mem z x ↔ (T.quotientModel hd).mem z y) : x = y := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep y
  obtain ⟨a,e,x,hq⟩ := q.property
  obtain ⟨b,f,y,hs⟩ := s.property
  apply Quotient.sound
  apply (T.equivalent_named_iff hq hs).mpr
  apply T.graph_extensionality hd hq.1 hs.1
  intro c g z hz
  obtain ⟨i,hi⟩ := T.graph_name_exists hd hz
  exact (T.member_named_iff hi hq).symm.trans
    ((H (T.mkSet hd i ⟨c,g,z,hi⟩)).trans (T.member_named_iff hi hs))

theorem quotient_pairing (hd : M.Empty d) (x y : T.Sets hd) :
    ∃ z, ∀ a, (T.quotientModel hd).mem a z ↔ a = x ∨ a = y := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep x
  obtain ⟨s,rfl⟩ := Quotient.exists_rep y
  obtain ⟨a,e,x,hq⟩ := q.property
  obtain ⟨b,f,y,hs⟩ := s.property
  obtain ⟨c,g,z,hz,h⟩ := T.graph_pairing hd hq.1 hs.1
  obtain ⟨i,hi⟩ := T.graph_name_exists hd hz
  refine ⟨T.mkSet hd i ⟨c,g,z,hi⟩,?_⟩
  intro a'
  obtain ⟨j,rfl⟩ := Quotient.exists_rep a'
  obtain ⟨A,E,R,hj⟩ := j.property
  exact (T.member_named_iff hj hi).trans ((h A E R).trans
    (or_congr ((T.equivalent_named_iff hj hq).symm.trans
      (T.mkSet_eq_iff hd j.property q.property).symm)
      ((T.equivalent_named_iff hj hs).symm.trans (T.mkSet_eq_iff hd j.property s.property).symm)))

theorem quotient_union (hd : M.Empty d) (x : T.Sets hd) :
    ∃ y, ∀ z, (T.quotientModel hd).mem z y ↔
      ∃ w, (T.quotientModel hd).mem w x ∧ (T.quotientModel hd).mem z w := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep x
  obtain ⟨a,e,x,hq⟩ := q.property
  obtain ⟨b,f,y,hy,hy'⟩ := T.graph_union hd hq.1
  obtain ⟨s,hs⟩ := T.graph_name_exists hd hy
  refine ⟨T.mkSet hd s ⟨b,f,y,hs⟩,?_⟩
  intro z
  obtain ⟨t,rfl⟩ := Quotient.exists_rep z
  obtain ⟨c,g,z,ht⟩ := t.property
  refine (T.member_named_iff ht hs).trans ((hy' c g z).trans ?_)
  constructor
  · rintro ⟨A,E,R,hG,hx,hz⟩
    obtain ⟨i,hi⟩ := T.graph_name_exists hd hG
    exact ⟨T.mkSet hd i ⟨A,E,R,hi⟩,(T.member_named_iff hi hq).mpr hx,
      (T.member_named_iff ht hi).mpr hz⟩
  · rintro ⟨w,hx,hz⟩
    obtain ⟨i,rfl⟩ := Quotient.exists_rep w
    obtain ⟨A,E,R,hi⟩ := i.property
    exact ⟨A,E,R,hi.1,(T.member_named_iff hi hq).mp hx,(T.member_named_iff ht hi).mp hz⟩

theorem quotient_power (hd : M.Empty d) (x : T.Sets hd) :
    ∃ y, ∀ z, (T.quotientModel hd).mem z y ↔
      ∀ w, (T.quotientModel hd).mem w z → (T.quotientModel hd).mem w x := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep x
  obtain ⟨a,e,x,hq⟩ := q.property
  obtain ⟨b,f,y,hy,hy'⟩ := T.graph_power hd hq.1
  obtain ⟨s,hs⟩ := T.graph_name_exists hd hy
  refine ⟨T.mkSet hd s ⟨b,f,y,hs⟩,?_⟩
  intro z
  obtain ⟨t,rfl⟩ := Quotient.exists_rep z
  obtain ⟨c,g,z,ht⟩ := t.property
  refine (T.member_named_iff ht hs).trans ((hy' c g z ht.1).trans ?_)
  constructor
  · intro H w hw
    obtain ⟨i,rfl⟩ := Quotient.exists_rep w
    obtain ⟨A,E,R,hi⟩ := i.property
    exact (T.member_named_iff hi hq).mpr (H A E R hi.1 ((T.member_named_iff hi ht).mp hw))
  · intro H A E R hG hw
    obtain ⟨i,hi⟩ := T.graph_name_exists hd hG
    exact (T.member_named_iff hi hq).mp (H (T.mkSet hd i ⟨A,E,R,hi⟩)
      ((T.member_named_iff hi ht).mpr hw))

theorem quotient_infinity (hd : M.Empty d) :
    ∃ x : T.Sets hd,
      (∃ y, (T.quotientModel hd).mem y x ∧ ∀ z, ¬ (T.quotientModel hd).mem z y) ∧
      ∀ y, (T.quotientModel hd).mem y x → ∃ z, (T.quotientModel hd).mem z x ∧
        ∀ w, (T.quotientModel hd).mem w z ↔ (T.quotientModel hd).mem w y ∨ w = y := by
  obtain ⟨a,e,x,hx,he,hs⟩ := T.graph_infinity hd
  obtain ⟨q,hq⟩ := T.graph_name_exists hd hx
  obtain ⟨hg,hempty⟩ := T.graph_empty hd
  obtain ⟨i,hi⟩ := T.graph_name_exists hd hg
  refine ⟨T.mkSet hd q ⟨a,e,x,hq⟩,⟨T.mkSet hd i ⟨d,d,d,hi⟩,
    (T.member_named_iff hi hq).mpr he,?_⟩,?_⟩
  · intro z hz
    obtain ⟨s,rfl⟩ := Quotient.exists_rep z
    obtain ⟨A,E,R,hs⟩ := s.property
    exact hempty A E R ((T.member_named_iff hs hi).mp hz)
  · intro y hy
    obtain ⟨s,rfl⟩ := Quotient.exists_rep y
    obtain ⟨A,E,R,hs'⟩ := s.property
    obtain ⟨j,hj,hjmem,hw⟩ := hs A E R ((T.member_named_iff hs' hq).mp hy)
    obtain ⟨z,hz⟩ := T.graph_name_exists hd hj
    refine ⟨T.mkSet hd z ⟨a,e,j,hz⟩,(T.member_named_iff hz hq).mpr hjmem,?_⟩
    intro w
    obtain ⟨t,rfl⟩ := Quotient.exists_rep w
    obtain ⟨b,f,y,ht⟩ := t.property
    exact (T.member_named_iff ht hz).trans ((hw b f y).trans
      (or_congr (T.member_named_iff ht hs').symm
        ((T.equivalent_named_iff ht hs').symm.trans (T.mkSet_eq_iff hd t.property s.property).symm)))

theorem quotient_foundation (hd : M.Empty d) (x : T.Sets hd)
    (hn : ∃ y, (T.quotientModel hd).mem y x) :
    ∃ y, (T.quotientModel hd).mem y x ∧
      ∀ z, (T.quotientModel hd).mem z x → ¬ (T.quotientModel hd).mem z y := by
  obtain ⟨q,rfl⟩ := Quotient.exists_rep x
  obtain ⟨a,e,x,hq⟩ := q.property
  obtain ⟨y,hy⟩ := hn
  obtain ⟨s,rfl⟩ := Quotient.exists_rep y
  obtain ⟨b,f,y,hs⟩ := s.property
  obtain ⟨z,hz,_⟩ := (T.member_named_iff hs hq).mp hy
  obtain ⟨j,hj,hmin⟩ := T.graph_foundation hd hq.1 ⟨z,hz⟩
  have hg : M.Graph d a e j := ⟨(T.relation_carrier hq.1.2.2.1 hd hj).2,hq.1.2⟩
  obtain ⟨t,ht⟩ := T.graph_name_exists hd hg
  refine ⟨T.mkSet hd t ⟨a,e,j,ht⟩,(T.member_named_iff ht hq).mpr
    ⟨j,hj,T.bisim_refl hd hg.2.2.1 hg.1⟩,?_⟩
  intro z hzx hzj
  obtain ⟨r,rfl⟩ := Quotient.exists_rep z
  obtain ⟨A,E,R,hr⟩ := r.property
  exact hmin A E R hr.1 ((T.member_named_iff hr hq).mp hzx) ((T.member_named_iff hr ht).mp hzj)

theorem quotient_class_extensionality (hd : M.Empty d) (a b : Classes M d)
    (H : ∀ x, (T.quotientModel hd).inClass x a ↔ (T.quotientModel hd).inClass x b) : a = b := by
  apply Subtype.ext
  exact T.graph_class_extensionality a.property b.property fun q hq => H (T.mkSet hd q hq)

/-- A genuine two-sorted quotient model of the stated set and class axioms. -/
theorem quotient_axioms (hd : M.Empty d) : TwoSortedSetAxioms (T.quotientModel hd) where
  empty := T.quotient_empty hd
  extensionality := T.quotient_extensionality hd
  pairing := T.quotient_pairing hd
  union := T.quotient_union hd
  power := T.quotient_power hd
  infinity := T.quotient_infinity hd
  foundation := T.quotient_foundation hd
  classExtensionality := T.quotient_class_extensionality hd
  comprehension := T.quotient_comprehension hd
  separation := T.quotient_separation hd
  replacement := T.quotient_replacement hd

theorem exists_two_sorted_model :
    ∃ (S C : Type u) (N : TwoSortedModel S C), TwoSortedSetAxioms N := by
  obtain ⟨d,hd⟩ := T.infinity
  exact ⟨T.Sets hd.1,Classes M d,T.quotientModel hd.1,T.quotient_axioms hd.1⟩

end Core
end Mereology
