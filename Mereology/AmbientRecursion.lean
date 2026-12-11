import Mereology.KelleyMorse

namespace Mereology

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

open TwoSortedSetAxioms (ClassRelation)
open ClassTemplate (val1 val2 val3)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4
local notation "v6" => Variable.succ v5

namespace ClassTemplate

theorem binary_comprehension (T : TwoSortedSetAxioms N) (P : ClassTemplate N [.set,.set]) :
    ∃ c, ∀ (a b : U), ClassRelation N c a b ↔
      P.holds (val2 N (s := .set) (t := .set) a b) := by
  let f : ClassTemplate N [.set] :=
    (((ClassTemplate.pair v2 v1 v0).conj (P.at2 v1 v0)).ex .set).ex .set
  obtain ⟨c,hc⟩ := ClassTemplate.comprehension T f
  have spec (p : U) : N.inClass p c ↔ ∃ a b : U, N.OrderedPair p a b ∧
      P.holds (val2 N (s := .set) (t := .set) a b) := by
    rw [hc]
    simp only [f,holds_ex,holds_conj,holds_pair,holds_at2,TwoSortedModel.Valuation.push,
      TwoSortedModel.domain,ClassTemplate.val2]
  refine ⟨c,fun a b => ⟨?_,?_⟩⟩
  · rintro ⟨p,hp,hpc⟩
    obtain ⟨a',b',hp',h⟩ := (spec p).mp hpc
    obtain ⟨rfl,rfl⟩ := T.orderedPair_coordinates hp hp'
    exact h
  · intro h
    exact ⟨T.orderedPair a b,T.orderedPair_spec a b,
      (spec _).mpr ⟨a,b,T.orderedPair_spec a b,h⟩⟩

theorem ordinalPredicate_least (T : TwoSortedSetAxioms N) (P : ClassTemplate N [.set])
    (h : ∃ i : N.Ordinal, P.holds (val1 N (s := .set) i.val)) :
    ∃ i : N.Ordinal, P.holds (val1 N (s := .set) i.val) ∧
      ∀ j : N.Ordinal, P.holds (val1 N (s := .set) j.val) → j ≠ i → N.mem i.val j.val := by
  obtain ⟨c,hc⟩ := ClassTemplate.comprehension T P
  exact T.ordinalPresentation.predicate_least T h ⟨c,fun i => hc i.val⟩

def mapSpec (F : Variable .class Γ) (x y : Variable .set Γ) : ClassTemplate N Γ :=
  ClassTemplate.classRelation F x y

theorem holds_mapSpec (F : Variable .class Γ) (x y : Variable .set Γ) (v : N.Valuation Γ) :
    (mapSpec F x y).holds v ↔ ClassRelation N (v .class F) (v .set x) (v .set y) := by
  simp only [mapSpec,holds_classRelation]

end ClassTemplate

/-- Recursion along a represented graph with set-sized immediate
predecessors and a least element in each represented nonempty subclass.
The result constructor turns the set of child values into a node value. -/
structure AmbientRecursion (N : TwoSortedModel U Cl) where
  node : ClassTemplate N [.set]
  edge : ClassTemplate N [.set,.set] -- child first
  result : ClassTemplate N [.set,.set,.set] -- node, child-value set, result
  edge_nodes : ∀ x y, edge.holds (val2 N x y) →
    node.holds (val1 N x) ∧ node.holds (val1 N y)
  children : ∀ y, node.holds (val1 N y) → ∃ b : U, ∀ x,
    N.mem x b ↔ edge.holds (val2 N x y)
  least : ∀ (p : ClassTemplate N [.set]),
    (∃ x, node.holds (val1 N x) ∧ p.holds (val1 N x)) →
    ∃ x, node.holds (val1 N x) ∧ p.holds (val1 N x) ∧
      ∀ y, edge.holds (val2 N y x) → ¬ p.holds (val1 N y)
  result_unique : ∀ x b, ∃! y, result.holds (val3 N x b y)

namespace AmbientRecursion

variable (R : AmbientRecursion N)
variable (T : TwoSortedSetAxioms N)

abbrev Node (x : U) := R.node.holds (val1 N (s := .set) x)
abbrev Child (y x : U) := R.edge.holds (val2 N (s := .set) (t := .set) y x)
abbrev Result (x b y : U) := R.result.holds (val3 N (s := .set) (t := .set) (k := .set) x b y)

private def childTotalSpec : ClassTemplate N [.set,.class] :=
  (((R.edge.at2 v0 v1).imp ((ClassTemplate.mapSpec v3 v1 v0).ex .set))).all .set

private def childImageSpec : ClassTemplate N [.set,.set,.class] :=
  ((ClassTemplate.atom (.setMem v0 v2)).iff
    (((R.edge.at2 v0 v2).conj (ClassTemplate.mapSpec v4 v0 v1)).ex .set)).all .set

private def equationSpec : ClassTemplate N [.set,.set,.class] :=
  (((childImageSpec R).at3 v1 v0 v3).conj (R.result.at3 v1 v0 v2)).ex .set

private def goodSpec : ClassTemplate N [.class] :=
  (((ClassTemplate.mapSpec v2 v1 v0).imp
    ((R.node.at1 v1).conj
      (((childTotalSpec R).at2 v1 v2).conj ((equationSpec R).at3 v1 v0 v2)))).all .set).all .set

/-- A partial solution contains all children whenever it contains a
value at a node. Compatibility is proved before taking their union. -/
def Good (F : Cl) : Prop :=
  ∀ x y, ClassRelation N F x y → R.Node x ∧
    (∀ z, R.Child z x → ∃ w, ClassRelation N F z w) ∧
      ∃ b, (∀ w, N.mem w b ↔ ∃ z, R.Child z x ∧ ClassRelation N F z w) ∧ R.Result x b y

attribute [local simp] ClassTemplate.holds_mapSpec TwoSortedModel.Valuation.push
  TwoSortedModel.domain ClassTemplate.val1 ClassTemplate.val2 ClassTemplate.val3

private theorem goodSpec_correct (F : Cl) :
    (goodSpec R).holds (val1 N (s := .class) F) ↔ R.Good F := by
  simp only [goodSpec,childTotalSpec,childImageSpec,equationSpec,Good,Node,Child,Result,
    ClassTemplate.holds_mapSpec,ClassTemplate.holds_all,ClassTemplate.holds_imp,
    ClassTemplate.holds_iff,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    ClassTemplate.holds_at1,ClassTemplate.holds_at2,ClassTemplate.holds_at3,
    ClassTemplate.holds_atom,ClassFormula.holds,val1,val2,val3,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]

private def valueSpec : ClassTemplate N [.set,.set] :=
  (((goodSpec R).at1 v0).conj (ClassTemplate.mapSpec v0 v1 v2)).ex .class

def Value (x y : U) : Prop := ∃ F, R.Good F ∧ ClassRelation N F x y

theorem valueSpec_correct (x y : U) :
    (valueSpec R).holds (val2 N (s := .set) (t := .set) x y) ↔ R.Value x y := by
  simp only [valueSpec,Value,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    ClassTemplate.holds_at1,ClassTemplate.holds_mapSpec,
    val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact exists_congr fun F => and_congr (goodSpec_correct R F) Iff.rfl

include T in
private theorem compatible {F G : Cl} {a b c : U}
    (hF : R.Good F) (hG : R.Good G)
    (hf : ClassRelation N F a b) (hg : ClassRelation N G a c) : b = c := by
  classical
  apply Classical.byContradiction
  intro hne
  let p : ClassTemplate N [.set] :=
    ((((ClassTemplate.mapSpec v2 v4 v1).conj
      ((ClassTemplate.mapSpec v3 v4 v0).conj (.atom (.neg (.setEq v1 v0))))).ex .set).ex .set
      |>.fix (s := .class) F |>.fix (s := .class) G)
  have ps (x : U) : p.holds (val1 N (s := .set) x) ↔
      ∃ u v, ClassRelation N F x u ∧ ClassRelation N G x v ∧ u ≠ v := by
    simp only [p,ClassTemplate.holds_fix,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
      ClassTemplate.holds_mapSpec,ClassTemplate.holds_atom,ClassFormula.holds,val1,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  obtain ⟨x,_,hx,hmin⟩ := R.least p
    ⟨a,(hF a b hf).1,(ps a).mpr ⟨b,c,hf,hg,hne⟩⟩
  obtain ⟨y,z,hy,hz,hyz⟩ := (ps x).mp hx
  obtain ⟨_,tf,bf,hbf,hrf⟩ := hF x y hy
  obtain ⟨_,tg,bg,hbg,hrg⟩ := hG x z hz
  have equalChildren : bf = bg := by
    apply T.extensionality
    intro w
    refine (hbf w).trans ((hbg w).trans ?_).symm
    constructor
    · rintro ⟨j,hj,hw⟩
      obtain ⟨w',hw'⟩ := tf j hj
      have e : w' = w := Classical.byContradiction
        (fun hn => hmin j hj ((ps j).mpr ⟨w',w,hw',hw,hn⟩))
      exact ⟨j,hj,e ▸ hw'⟩
    · rintro ⟨j,hj,hw⟩
      obtain ⟨w',hw'⟩ := tg j hj
      have e : w = w' := Classical.byContradiction
        (fun hn => hmin j hj ((ps j).mpr ⟨w,w',hw,hw',hn⟩))
      exact ⟨j,hj,e.symm ▸ hw'⟩
  subst bg
  obtain ⟨u,_,hu⟩ := R.result_unique x bf
  exact hyz ((hu y hrf).trans (hu z hrg).symm)

include T in
theorem value_unique {x y z : U} (hy : R.Value x y) (hz : R.Value x z) : y = z := by
  obtain ⟨F,hF,hy⟩ := hy
  obtain ⟨G,hG,hz⟩ := hz
  exact R.compatible T hF hG hy hz

include T in
theorem value_equation {x y : U} (hy : R.Value x y) :
    ∃ b, (∀ w, N.mem w b ↔ ∃ z, R.Child z x ∧ R.Value z w) ∧ R.Result x b y := by
  obtain ⟨F,hF,h⟩ := hy
  obtain ⟨_,ht,b,hb,hr⟩ := hF x y h
  refine ⟨b,fun w => (hb w).trans ?_,hr⟩
  constructor
  · rintro ⟨z,hz,hw⟩
    exact ⟨z,hz,F,hF,hw⟩
  · rintro ⟨z,hz,hw⟩
    obtain ⟨u,hu⟩ := ht z hz
    exact ⟨z,hz,R.value_unique T ⟨F,hF,hu⟩ hw ▸ hu⟩

include T in
theorem value_exists {a : U} (ha : R.Node a) : ∃! y, R.Value a y := by
  classical
  suffices h : ∃ y, R.Value a y by
    obtain ⟨y,hy⟩ := h
    exact ⟨y,hy,fun z hz => R.value_unique T hz hy⟩
  apply Classical.byContradiction
  intro hn
  let p : ClassTemplate N [.set] := (((valueSpec R).at2 v1 v0).ex .set).neg
  have ps (x : U) : p.holds (val1 N (s := .set) x) ↔ ¬ ∃ y, R.Value x y := by
    simp only [p,ClassTemplate.holds_ex,ClassTemplate.holds_neg,ClassTemplate.holds_at2,val1,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    exact not_congr (exists_congr (valueSpec_correct R x))
  obtain ⟨x,hx,hp,hmin⟩ := R.least p ⟨a,ha,(ps a).mpr hn⟩
  have missing := (ps x).mp hp
  have earlier (z : U) (hz : R.Child z x) : ∃ w, R.Value z w :=
    Classical.byContradiction fun h => hmin z hz ((ps z).mpr h)
  obtain ⟨g,hg⟩ := ClassTemplate.binary_comprehension T (valueSpec R)
  have gspec (z w : U) : ClassRelation N g z w ↔ R.Value z w :=
    (hg z w).trans (valueSpec_correct R z w)
  obtain ⟨b,hb⟩ := R.children x hx
  obtain ⟨u,hu⟩ := T.classReplacement g b
    (fun z hz => (earlier z ((hb z).mp hz)).imp fun w => (gspec z w).mpr)
    (fun z w w' _ hw hw' => R.value_unique T ((gspec z w).mp hw) ((gspec z w').mp hw'))
  obtain ⟨y,hy,_⟩ := R.result_unique x u
  let f : ClassTemplate N [.set,.set] :=
    (((ClassTemplate.atom (.setEq v2 v0)).conj (ClassTemplate.atom (.setEq v3 v1))).disj
      ((valueSpec R).at2 v2 v3) |>.fix (s := .set) x |>.fix (s := .set) y)
  obtain ⟨F,hF⟩ := ClassTemplate.binary_comprehension T f
  have fs (a b : U) : ClassRelation N F a b ↔ (a = x ∧ b = y) ∨ R.Value a b := by
    rw [hF]
    simp only [f,ClassTemplate.holds_fix,ClassTemplate.holds_disj,ClassTemplate.holds_conj,
      ClassTemplate.holds_at2,ClassTemplate.holds_atom,ClassFormula.holds,val2,
      TwoSortedModel.Valuation.push]
    exact or_congr Iff.rfl (valueSpec_correct R a b)
  have earlier_values (a z w : U) (hz : R.Child z a)
      (ha : a = x ∨ ∃ t, R.Value a t) :
      ClassRelation N F z w ↔ R.Value z w := by
    refine (fs z w).trans ⟨?_,Or.inr⟩
    rintro (⟨he,_⟩ | h)
    · subst z
      rcases ha with he | ⟨t,ht⟩
      · subst a
        exact (missing (earlier x hz)).elim
      · obtain ⟨G,hG,hGt⟩ := ht
        obtain ⟨v,hv⟩ := (hG a t hGt).2.1 x hz
        exact (missing ⟨v,G,hG,hv⟩).elim
    · exact h
  have good : R.Good F := by
    intro a w hw
    rcases (fs a w).mp hw with ⟨rfl,rfl⟩ | h
    · refine ⟨hx,fun z hz => (earlier z hz).imp fun w => (fs z w).mpr ∘ Or.inr, u, ?_,hy⟩
      intro w
      exact (hu w).trans (exists_congr fun z => ⟨fun ⟨hz,hzw⟩ =>
        ⟨(hb z).mp hz,(fs z w).mpr (Or.inr ((gspec z w).mp hzw))⟩,
        fun ⟨hz,hzw⟩ => ⟨(hb z).mpr hz,(gspec z w).mpr
          ((earlier_values a z w hz (Or.inl rfl)).mp hzw)⟩⟩)
    · obtain ⟨b,hb,hr⟩ := R.value_equation T h
      obtain ⟨G,hG,hGw⟩ := h
      refine ⟨(hG a w hGw).1,?_,b,?_,hr⟩
      · intro z hz
        obtain ⟨v,hv⟩ := (hG a w hGw).2.1 z hz
        exact ⟨v,(fs z v).mpr (Or.inr ⟨G,hG,hv⟩)⟩
      · intro v
        exact (hb v).trans (exists_congr fun z => ⟨fun ⟨hz,hv⟩ =>
          ⟨hz,(fs z v).mpr (Or.inr hv)⟩,
          fun ⟨hz,hv⟩ => ⟨hz,(earlier_values a z v hz (Or.inr ⟨w,G,hG,hGw⟩)).mp hv⟩⟩)
  exact missing ⟨y,F,good,(fs x y).mpr (Or.inl ⟨rfl,rfl⟩)⟩

include T in
theorem solution :
    ∃ F : Cl, R.Good F ∧ (∀ x, R.Node x → ∃! y, ClassRelation N F x y) ∧
      ∀ x y, ClassRelation N F x y ↔ R.Value x y := by
  obtain ⟨F,hF⟩ := ClassTemplate.binary_comprehension T (valueSpec R)
  have fs (x y : U) := (hF x y).trans (valueSpec_correct R x y)
  refine ⟨F,?_,?_,fs⟩
  · intro x y h
    have v := (fs x y).mp h
    obtain ⟨b,hb,hr⟩ := R.value_equation T v
    obtain ⟨G,hG,hg⟩ := v
    exact ⟨(hG x y hg).1,fun z hz => ((R.value_exists T (R.edge_nodes z x hz).1).imp
        fun w hw => (fs z w).mpr hw.1),
      b,fun w => (hb w).trans (exists_congr fun z => and_congr Iff.rfl (fs z w).symm),hr⟩
  · intro x hx
    obtain ⟨y,hy,huniq⟩ := R.value_exists T hx
    exact ⟨y,(fs x y).mpr hy,fun z hz => huniq z ((fs x z).mp hz)⟩

end AmbientRecursion
end Mereology
