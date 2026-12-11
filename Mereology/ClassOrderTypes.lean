import Mereology.AmbientPairs

namespace Mereology

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

open TwoSortedSetAxioms (ClassRelation)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4
local notation "v6" => Variable.succ v5
local notation "v7" => Variable.succ v6
local notation "v8" => Variable.succ v7

/-- A represented strict linear order whose predecessor segments are
sets and whose nonempty represented subclasses have a least element. -/
structure SetLikeClassOrder (N : TwoSortedModel U Cl) where
  domain : U → Prop
  lt : U → U → Prop
  spec : ClassTemplate N [.set,.set]
  spec_correct : ∀ a b, spec.holds (ClassTemplate.val2 N (s := .set) (t := .set) a b) ↔ lt a b
  endpoints : ∀ {a b}, lt a b → domain a ∧ domain b
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ {a b c}, lt a b → lt b c → lt a c
  total : ∀ {a b}, domain a → domain b → lt a b ∨ a = b ∨ lt b a
  least : ∀ c : Cl, (∃ a, domain a ∧ N.inClass a c) →
    ∃ a, domain a ∧ N.inClass a c ∧ ∀ b, domain b → N.inClass b c → b ≠ a → lt a b
  segment : ∀ a, domain a → ∃ s, ∀ b, N.mem b s ↔ lt b a

namespace SetLikeClassOrder

variable (R : SetLikeClassOrder N) (T : TwoSortedSetAxioms N)

@[simp] theorem spec_at (a b : Variable .set Γ) (v : N.Valuation Γ) :
    (R.spec.at2 a b).holds v ↔ R.lt (v .set a) (v .set b) :=
  (ClassTemplate.holds_at2 ..).trans (R.spec_correct ..)

theorem asymm {x y : U} (h : R.lt x y) : ¬ R.lt y x := fun h' => R.irrefl _ (R.trans h h')


/-- A class graph witnesses a comparison of a predecessor segment
with the members of an ordinal. Only its restriction is relevant. -/
structure SegmentIso (a : U) (i : N.Ordinal) (f : Cl) : Prop where
  map : ∀ x, R.lt x a → ∃ y, N.mem y i.val ∧ ClassRelation N f x y
  onto : ∀ y, N.mem y i.val → ∃ x, R.lt x a ∧ ClassRelation N f x y
  agrees : ∀ x x' y y', R.lt x a → R.lt x' a → N.mem y i.val → N.mem y' i.val →
    ClassRelation N f x y → ClassRelation N f x' y' →
      (x = x' ↔ y = y') ∧ (R.lt x x' ↔ N.mem y y')

def HasType (a : U) (i : N.Ordinal) : Prop := ∃ f, R.SegmentIso a i f

private def disagrees : ClassTemplate N [.class,.class,.set,.set,.set,.set,.set] :=
  let body : ClassTemplate N [.set,.set,.class,.class,.set,.set,.set,.set,.set] :=
    ((R.spec.at2 v8 v4).conj (R.spec.at2 v8 v5)).conj
      ((ClassTemplate.atom (.setMem v1 v6)).conj
        ((ClassTemplate.atom (.setMem v0 v7)).conj
          ((ClassTemplate.classRelation v2 v8 v1).conj
            ((ClassTemplate.classRelation v3 v8 v0).conj
              (ClassTemplate.atom (.neg (.setEq v1 v0)))))))
  (body.ex .set).ex .set

include T

private theorem represented_disagreement {a b : U} {i j : N.Ordinal} {f g : Cl} :
    ∃ c : Cl, ∀ x, N.inClass x c ↔ R.lt x a ∧ R.lt x b ∧
      ∃ y z, N.mem y i.val ∧ N.mem z j.val ∧
        ClassRelation N f x y ∧ ClassRelation N g x z ∧ y ≠ z := by
  let p := ((((((R.disagrees.fix (s := .class) f).fix (s := .class) g).fix
    (s := .set) a).fix (s := .set) b).fix (s := .set) i.val).fix (s := .set) j.val)
  obtain ⟨c,hc⟩ := ClassTemplate.comprehension T p
  refine ⟨c,fun x => (hc x).trans ?_⟩
  simp only [p,disagrees,ClassTemplate.holds_fix,ClassTemplate.holds_ex,
    ClassTemplate.holds_conj,ClassTemplate.holds_atom,ClassTemplate.holds_classRelation,
    spec_at,ClassFormula.holds,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact ⟨fun ⟨y,z,⟨h₁,h₂⟩,h⟩ => ⟨h₁,h₂,y,z,h⟩,
    fun ⟨h₁,h₂,y,z,h⟩ => ⟨y,z,⟨h₁,h₂⟩,h⟩⟩

private theorem segment_agreement {a b : U} {i j : N.Ordinal} {f g : Cl}
    (hf : R.SegmentIso a i f) (hg : R.SegmentIso b j g)
    {x y z : U} (hxa : R.lt x a) (hxb : R.lt x b)
    (hyi : N.mem y i.val) (hzj : N.mem z j.val)
    (hfy : ClassRelation N f x y) (hgz : ClassRelation N g x z) : y = z := by
  classical
  apply Classical.byContradiction
  intro ne
  obtain ⟨c,hc⟩ := R.represented_disagreement T (a := a) (b := b) (i := i) (j := j) (f := f) (g := g)
  obtain ⟨w,_,hw,hm⟩ := R.least c ⟨x,(R.endpoints hxa).1,
    (hc x).mpr ⟨hxa,hxb,y,z,hyi,hzj,hfy,hgz,ne⟩⟩
  obtain ⟨hwa,hwb,v,u,hvi,huj,hfv,hgu,hn⟩ := (hc w).mp hw
  have agreeEarlier (s t r : U) (hs : R.lt s w) (ht : N.mem t i.val)
      (hr : N.mem r j.val) (h₁ : ClassRelation N f s t) (h₂ : ClassRelation N g s r) : t = r := by
    apply Classical.byContradiction
    intro e
    have hx := (hc s).mpr ⟨R.trans hs hwa,R.trans hs hwb,t,r,ht,hr,h₁,h₂,e⟩
    exact R.asymm hs (hm s (R.endpoints hs).1 hx (fun e' => R.irrefl _ (e' ▸ hs)))
  have hvo := T.ordinal_member i.property hvi
  have huo := T.ordinal_member j.property huj
  rcases T.ordinal_trichotomy hvo huo with hvu | he | huv
  · have hvj := j.property.1 _ _ hvu huj
    obtain ⟨s,hsb,hsv⟩ := hg.onto v hvj
    have hsw := (hg.agrees s w v u hsb hwb hvj huj hsv hgu).2.mpr hvu
    have hsa := R.trans hsw hwa
    obtain ⟨t,hti,hst⟩ := hf.map s hsa
    have et := agreeEarlier s t v hsw hti hvj hst hsv
    have he := (hf.agrees s w t v hsa hwa hti hvi hst hfv).1.mpr et
    exact R.irrefl _ (he ▸ hsw)
  · exact hn he
  · have hui := i.property.1 _ _ huv hvi
    obtain ⟨s,hsa,hsu⟩ := hf.onto u hui
    have hsw := (hf.agrees s w u v hsa hwa hui hvi hsu hfv).2.mpr huv
    have hsb := R.trans hsw hwb
    obtain ⟨t,htj,hst⟩ := hg.map s hsb
    have et := agreeEarlier s u t hsw hui htj hsu hst
    have he := (hg.agrees s w t u hsb hwb htj huj hst hgu).1.mpr et.symm
    exact R.irrefl _ (he ▸ hsw)

omit T in
private theorem cut {a b : U} {i : N.Ordinal} {f : Cl} (hf : R.SegmentIso a i f)
    (hab : R.lt b a) {j : N.Ordinal} (hji : N.mem j.val i.val)
    (hfb : ClassRelation N f b j.val) : R.SegmentIso b j f where
  map x hx := by
    have hxa := R.trans hx hab
    obtain ⟨y,hy,hfy⟩ := hf.map x hxa
    exact ⟨y,(hf.agrees x b y j.val hxa hab hy hji hfy hfb).2.mp hx,hfy⟩
  onto y hy := by
    have hyi := i.property.1 _ _ hy hji
    obtain ⟨x,hx,hfx⟩ := hf.onto y hyi
    exact ⟨x,(hf.agrees x b y j.val hx hab hyi hji hfx hfb).2.mpr hy,hfx⟩
  agrees x x' y y' hx hx' hy hy' hfy hfy' :=
    hf.agrees x x' y y' (R.trans hx hab) (R.trans hx' hab) (i.property.1 _ _ hy hji)
      (i.property.1 _ _ hy' hji) hfy hfy'

theorem type_unique {a : U} {i j : N.Ordinal} (hi : R.HasType a i)
    (hj : R.HasType a j) : i = j := by
  obtain ⟨f,hf⟩ := hi
  obtain ⟨g,hg⟩ := hj
  rcases T.ordinalFrame.trichotomy i j with h | e | h
  · obtain ⟨x,hx,hgx⟩ := hg.onto i.val h
    obtain ⟨y,hy,hfy⟩ := hf.map x hx
    have e := R.segment_agreement T hf hg hx hx hy h hfy hgx
    exact (T.mem_irrefl _ (e ▸ hy)).elim
  · exact e
  · obtain ⟨x,hx,hfx⟩ := hf.onto j.val h
    obtain ⟨y,hy,hgy⟩ := hg.map x hx
    have e := R.segment_agreement T hg hf hx hx hy h hgy hfx
    exact (T.mem_irrefl _ (e ▸ hy)).elim

theorem type_increasing {a b : U} {i j : N.Ordinal} (hab : R.lt a b)
    (hi : R.HasType a i) (hj : R.HasType b j) : N.mem i.val j.val := by
  obtain ⟨g,hg⟩ := hj
  obtain ⟨z,hz,hgz⟩ := hg.map a hab
  let k : N.Ordinal := ⟨z,T.ordinal_member j.property hz⟩
  have ej := R.type_unique T hi ⟨g,R.cut hg hab (j := k) hz hgz⟩
  exact ej.symm ▸ hz

omit T in
theorem type_initial {a : U} {i j : N.Ordinal} (hi : R.HasType a i)
    (hji : N.mem j.val i.val) : ∃ x, R.lt x a ∧ R.HasType x j := by
  obtain ⟨g,hg⟩ := hi
  obtain ⟨x,hx,hgx⟩ := hg.onto j.val hji
  exact ⟨x,hx,g,R.cut hg hx hji hgx⟩

private def isoMap : ClassTemplate N [.set,.set,.class] :=
  (((R.spec.at2 v0 v1).imp
    (((ClassTemplate.atom (.setMem v0 v3)).conj (ClassTemplate.classRelation v4 v1 v0)).ex .set))).all .set

private def isoOnto : ClassTemplate N [.set,.set,.class] :=
  (((ClassTemplate.atom (.setMem v0 v2)).imp
    (((R.spec.at2 v0 v2).conj (ClassTemplate.classRelation v4 v0 v1)).ex .set))).all .set

private def isoAgrees : ClassTemplate N [.set,.set,.class] :=
  let body : ClassTemplate N [.set,.set,.set,.set,.set,.set,.class] :=
    (((R.spec.at2 v3 v4).conj (R.spec.at2 v2 v4)).conj
      (((ClassTemplate.atom (.setMem v1 v5)).conj (ClassTemplate.atom (.setMem v0 v5))).conj
        ((ClassTemplate.classRelation v6 v3 v1).conj (ClassTemplate.classRelation v6 v2 v0)))).imp
      (((ClassTemplate.atom (.setEq v3 v2)).iff (ClassTemplate.atom (.setEq v1 v0))).conj
        ((R.spec.at2 v3 v2).iff (ClassTemplate.atom (.setMem v1 v0))))
  (((body.all .set).all .set).all .set).all .set

def typeSpec : ClassTemplate N [.set,.set] :=
  let map := R.isoMap.at3 (Γ := [.class,.set,.set]) v1 v2 v0
  let onto := R.isoOnto.at3 (Γ := [.class,.set,.set]) v1 v2 v0
  let agrees := R.isoAgrees.at3 (Γ := [.class,.set,.set]) v1 v2 v0
  (map.conj (onto.conj agrees)).ex .class

omit T in
theorem typeSpec_correct (a : U) (i : N.Ordinal) :
    R.typeSpec.holds (ClassTemplate.val2 N (s := .set) (t := .set) a i.val) ↔ R.HasType a i := by
  simp only [typeSpec,isoMap,isoOnto,isoAgrees,ClassTemplate.holds_ex,ClassTemplate.holds_all,
    ClassTemplate.holds_imp,ClassTemplate.holds_conj,ClassTemplate.holds_iff,ClassTemplate.holds_at3,
    ClassTemplate.holds_atom,ClassTemplate.holds_classRelation,spec_at,ClassFormula.holds,
    ClassTemplate.val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨f,h₁,h₂,h₃⟩
    exact ⟨f,h₁,h₂,fun x x' y y' hxa hx'a hy hy' hfx hfx' =>
      h₃ x x' y y' ⟨⟨hxa,hx'a⟩,⟨hy,hy'⟩,hfx,hfx'⟩⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,hf.map,hf.onto,fun x x' y y' h =>
      hf.agrees x x' y y' h.1.1 h.1.2 h.2.1.1 h.2.1.2 h.2.2.1 h.2.2.2⟩

def ordinalTypeSpec : ClassTemplate N [.set,.set] :=
  (ClassTemplate.atom (.ordinalSpec v1)).conj R.typeSpec

omit T in
theorem ordinalTypeSpec_correct (a x : U) :
    R.ordinalTypeSpec.holds (ClassTemplate.val2 N (s := .set) (t := .set) a x) ↔
      ∃ i : N.Ordinal, x = i.val ∧ R.HasType a i := by
  simp only [ordinalTypeSpec,ClassTemplate.holds_conj,ClassTemplate.holds_atom,
    ClassFormula.holds_ordinalSpec,ClassTemplate.val2,TwoSortedModel.Valuation.push]
  exact ⟨fun ⟨hx,h⟩ => ⟨⟨x,hx⟩,rfl,(R.typeSpec_correct a ⟨x,hx⟩).mp h⟩,
    fun ⟨i,e,h⟩ => ⟨e.symm ▸ i.property,by rw [e]; exact (R.typeSpec_correct a i).mpr h⟩⟩

private def ordinalTypeGraph : ClassTemplate N [.set] :=
  ClassTemplate.ex .set (ClassTemplate.ex .set
    ((ClassTemplate.pair v2 v1 v0).conj (R.ordinalTypeSpec.at2 v1 v0)))

private theorem ordinalTypeGraph_correct {c : Cl}
    (hc : ∀ x, N.inClass x c ↔ R.ordinalTypeGraph.holds (ClassTemplate.val1 N (s := .set) x))
    (a b : U) : ClassRelation N c a b ↔ ∃ i : N.Ordinal, b = i.val ∧ R.HasType a i := by
  constructor
  · rintro ⟨p,hp,hpc⟩
    have h := (hc p).mp hpc
    simp only [ordinalTypeGraph,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_pair,
      ClassTemplate.holds_at2,ClassTemplate.val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain] at h
    obtain ⟨x,y,hp',hy⟩ := h
    obtain ⟨rfl,rfl⟩ := T.orderedPair_coordinates hp hp'
    exact (R.ordinalTypeSpec_correct a b).mp hy
  · intro h
    refine ⟨T.orderedPair a b,T.orderedPair_spec a b,(hc _).mpr ?_⟩
    simp only [ordinalTypeGraph,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_pair,
      ClassTemplate.holds_at2,ClassTemplate.val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    exact ⟨a,b,T.orderedPair_spec a b,(R.ordinalTypeSpec_correct a b).mpr h⟩

/-- Internally well-ordered predecessor sets have ordinal order types.
The proof builds the graph by comprehension and uses replacement only
on a single predecessor set of a least possible counterexample. -/
theorem hasType (a : U) (ha : R.domain a) : ∃ i, R.HasType a i := by
  classical
  apply Classical.byContradiction
  intro na
  let f : ClassTemplate N [.set] := ((R.ordinalTypeSpec.at2 v1 v0).ex .set).neg
  obtain ⟨c,hc⟩ := ClassTemplate.comprehension T f
  have bad (x : U) : N.inClass x c ↔ ¬ ∃ i, R.HasType x i := by
    rw [hc]
    simp only [f,ClassTemplate.holds_neg,ClassTemplate.holds_ex,ClassTemplate.holds_at2,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    exact not_congr ⟨fun ⟨y,hy⟩ => by
      obtain ⟨i,_,h⟩ := (R.ordinalTypeSpec_correct x y).mp hy
      exact ⟨i,h⟩,fun ⟨i,hi⟩ => ⟨i.val,(R.ordinalTypeSpec_correct x i.val).mpr ⟨i,rfl,hi⟩⟩⟩
  obtain ⟨b,hb,hn,hm⟩ := R.least c ⟨a,ha,(bad a).mpr na⟩
  have earlier (x : U) (h : R.lt x b) : ∃ i, R.HasType x i := by
    apply Classical.byContradiction
    intro nx
    exact R.asymm h (hm x (R.endpoints h).1 ((bad x).mpr nx) (fun e => R.irrefl _ (e ▸ h)))
  obtain ⟨d,hd⟩ := R.segment b hb
  obtain ⟨g,hg⟩ := ClassTemplate.comprehension T R.ordinalTypeGraph
  have graph := R.ordinalTypeGraph_correct T hg
  obtain ⟨r,hr⟩ := T.classReplacement g d (by
    intro x hx
    obtain ⟨i,hi⟩ := earlier x ((hd x).mp hx)
    exact ⟨i.val,(graph x _).mpr ⟨i,rfl,hi⟩⟩) (by
    intro x y z _ hy hz
    obtain ⟨i,rfl,hi⟩ := (graph x y).mp hy
    obtain ⟨j,rfl,hj⟩ := (graph x z).mp hz
    exact congrArg Subtype.val (R.type_unique T hi hj))
  have hr' (y : U) : N.mem y r ↔ ∃ x, R.lt x b ∧ ClassRelation N g x y :=
    (hr y).trans (exists_congr fun x => and_congr (hd x) Iff.rfl)
  have each (x : U) (hx : N.mem x r) : N.OrdinalSet x := by
    obtain ⟨w,_,hw⟩ := (hr' x).mp hx
    obtain ⟨i,rfl,_⟩ := (graph w x).mp hw
    exact i.property
  have hord : N.OrdinalSet r := by
    constructor
    · intro x y hxy hy
      obtain ⟨w,hw,hwg⟩ := (hr' y).mp hy
      obtain ⟨j,rfl,hj⟩ := (graph w y).mp hwg
      let i : N.Ordinal := ⟨x,T.ordinal_member j.property hxy⟩
      obtain ⟨v,hvw,hv⟩ := R.type_initial hj (j := i) hxy
      exact (hr' x).mpr ⟨v,R.trans hvw hw,(graph v x).mpr ⟨i,rfl,hv⟩⟩
    · intro x y hx hy
      exact T.ordinal_trichotomy (each x hx) (each y hy)
  apply (bad b).mp hn
  refine ⟨⟨r,hord⟩,g,?_⟩
  constructor
  · intro x hx
    obtain ⟨i,hi⟩ := earlier x hx
    have h := (graph x i.val).mpr ⟨i,rfl,hi⟩
    exact ⟨i.val,(hr' _).mpr ⟨x,hx,h⟩,h⟩
  · exact fun y hy => (hr' y).mp hy
  · intro x x' y y' hx hx' _ _ h₁ h₂
    obtain ⟨i,rfl,hi⟩ := (graph x y).mp h₁
    obtain ⟨j,rfl,hj⟩ := (graph x' y').mp h₂
    have mono := R.type_increasing T (a := x) (b := x') (i := i) (j := j)
    have mono' := R.type_increasing T (a := x') (b := x) (i := j) (j := i)
    constructor
    · exact ⟨fun e => congrArg Subtype.val (R.type_unique T (e ▸ hi) hj),fun e => by
        rcases R.total (R.endpoints hx).1 (R.endpoints hx').1 with h | h | h
        · exact (T.mem_irrefl j.val (e ▸ mono h hi hj)).elim
        · exact h
        · exact (T.mem_irrefl j.val (e ▸ mono' h hj hi)).elim⟩
    · refine ⟨fun h => mono h hi hj,fun h => ?_⟩
      rcases R.total (R.endpoints hx).1 (R.endpoints hx').1 with he | he | he
      · exact he
      · exact (T.mem_irrefl j.val ((congrArg Subtype.val (R.type_unique T (he ▸ hi) hj)) ▸ h)).elim
      · exact (T.mem_asymm h (mono' he hj hi)).elim

end SetLikeClassOrder
end Mereology
