import Mereology.MarkerGraphDomain

namespace Mereology

open LanguageStructure OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (K : RepresentedProfiles.Admission T E H)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3

namespace RepresentedProfiles
open ClassTemplate

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

local notation "A" => (aggregates T E H K)
local notation "J" => (interpretation T E H K)
local notation "D" => Aggregate T E H
local notation "Met" => (A).structureOf
local notation "mk" => (A).marker
local notation "O" => T.ordinalFrame

def edgeFormula {D₁ : Type u} (B : LanguageStructure D₁) :
    Defined B 3 (fun v => B.Edge (v 0) (v 1) (v 2)) := by
  open_formula

def edgeTemplate (r : D) (a b : Variable .class Γ) : ClassTemplate N Γ :=
  (J).openFormula (extend (.inr r.val) (extend (.inl a) (extend (.inl b) Fin.elim0)))
    (edgeFormula (Met)).formula

theorem edgeTemplate_correct (r : D) (a b : Variable .class Γ) (w : N.Valuation Γ)
    (x y : D) (ha : w .class a = x.val) (hb : w .class b = y.val) :
    (edgeTemplate T E H K r a b).holds w ↔ (Met).Edge r x y := by
  have h (i : Fin 3) : ((extend (.inr r.val) (extend (.inl a) (extend (.inl b) Fin.elim0))) i :
      Argument N Γ .class).read w = (J).repr (extend r (extend x (extend y Fin.elim0)) i) := by
    refine Fin.cases rfl (fun i => Fin.cases ha (fun j => Fin.cases hb (fun k => Fin.elim0 k) j) i) i
  exact ((J).openFormula_correct _ _ w _ h).trans ((edgeFormula (Met)).correct _)

def graphChild (e : D) : ClassTemplate N [.set,.set] :=
  ((((markerClass T E).at2 v2 v1).conj ((markerClass T E).at2 v3 v0)).conj
    (edgeTemplate T E H K e v0 v1)).ex .class |>.ex .class

theorem graphChild_correct (e : D) (x y : U) :
    (graphChild T E H K e).holds (val2 N (s := .set) (t := .set) x y) ↔
      ∃ i j : N.Ordinal, x = i.val ∧ y = j.val ∧ (Met).Edge e (mk j) (mk i) := by
  simp only [graphChild,holds_ex,holds_conj,holds_at2,val2,TwoSortedModel.Valuation.push,
    TwoSortedModel.domain]
  constructor
  · rintro ⟨c,d,⟨hc,hd⟩,he⟩
    obtain ⟨i,rfl,rfl⟩ := (markerClass_correct T E H K x c).mp hc
    obtain ⟨j,rfl,rfl⟩ := (markerClass_correct T E H K y d).mp hd
    exact ⟨i,j,rfl,rfl,(edgeTemplate_correct T E H K e v0 v1 _ _ _ rfl rfl).mp he⟩
  · rintro ⟨i,j,rfl,rfl,he⟩
    exact ⟨(mk i).val,(mk j).val,
      ⟨(markerClass_correct T E H K _ _).mpr ⟨i,rfl,rfl⟩,
        (markerClass_correct T E H K _ _).mpr ⟨j,rfl,rfl⟩⟩,
      (edgeTemplate_correct T E H K e v0 v1 _ _ _ rfl rfl).mpr he⟩

private theorem marker_bounded {i j : N.Ordinal} {a : D}
    (ha : (Met).AtomicPart (mk i) a) (hb : (Met).Bounded a (mk j)) : N.mem i.val j.val := by
  obtain ⟨b,⟨_,h⟩ | ⟨x,hx,_⟩,hbelow⟩ := hb _ ha
  · exact (A).below_iff.mp (h.symm ▸ hbelow)
  · exact ((A).empty_marker i).2 ⟨x,hx⟩ |>.elim

def graphRecursion (core : Core (Met)) {d a e r : Aggregate T E H}
    (hd : (Met).Empty d) (hg : (Met).MarkerGraph d a e r) : AmbientRecursion N where
  node := markerIn T E H a
  edge := graphChild T E H K e
  result := .atom (.setEq v2 v1)
  edge_nodes x y h := by
    obtain ⟨i,j,rfl,rfl,he⟩ := (graphChild_correct T E H K e x y).mp h
    have hrel : (Met).RelationOn d a a e := hg.1.2.2.1
    have h' : (Met).AtomicPart (mk j) a ∧ (Met).AtomicPart (mk i) a :=
      Core.relation_carrier core hrel hd he
    exact ⟨(markerIn_correct T E H K a i.val).mpr ⟨i,rfl,h'.2⟩,
      (markerIn_correct T E H K a j.val).mpr ⟨j,rfl,h'.1⟩⟩
  children y _ := by
    have hbounded : ∃ b : D, (Met).Empty b ∧ (Met).Bounded a b := hg.1.2.1
    obtain ⟨b,hb,hbound⟩ := hbounded
    obtain ⟨j,hj⟩ := (A).empty_iff.mp hb
    rw [hj] at hbound
    let f : ClassTemplate N [.set] := ((graphChild T E H K e).at2 v1 v0).fix (s := .set) y
    obtain ⟨p,hp⟩ := T.separate_definable j.val _ (RepresentedCoding.unary_of_template f _ (fun x =>
      (Iff.rfl : f.holds _ ↔ f.holds _)))
    refine ⟨p,fun x => (hp x).trans ?_⟩
    have hf : f.holds (val1 N (s := .set) x) ↔
        (graphChild T E H K e).holds (val2 N (s := .set) (t := .set) x y) := by
      simp only [f,holds_fix,holds_at2,val1,val2,TwoSortedModel.Valuation.push]
    refine ⟨fun h => hf.mp h.2,fun h => ⟨?_,hf.mpr h⟩⟩
    obtain ⟨i,k,rfl,rfl,he⟩ := (graphChild_correct T E H K e x y).mp h
    exact marker_bounded T E H K ((core.relation_carrier (d := d) (e := e) (a := a) (b := a) hg.1.2.2.1 hd he)).2 hbound
  least p hex := by
    obtain ⟨x,hx,hpx⟩ := hex
    obtain ⟨i,rfl,hi⟩ := (markerIn_correct T E H K a x).mp hx
    let f := (markerIn T E H a).conj p
    have hf (j : N.Ordinal) :
        f.holds (val1 N (s := .set) j.val) ↔
          (Met).AtomicPart (mk j) a ∧ p.holds (val1 N (s := .set) j.val) := by
      refine (holds_conj ..).trans (and_congr ?_ Iff.rfl)
      exact (markerIn_correct T E H K a j.val).trans
        ⟨fun ⟨k,eq,hk⟩ => (Subtype.ext eq : j = k).symm ▸ hk,fun hk => ⟨j,rfl,hk⟩⟩
    obtain ⟨b,hb⟩ := marker_aggregate T E H K f ⟨i,(hf i).mpr ⟨hi,hpx⟩⟩
    have hba : (Met).part b a := core.part_iff_atomicParts.mpr (by
      intro q hq
      obtain ⟨j,rfl,hj⟩ := (hb q).mp hq
      exact ((hf j).mp hj).1)
    have hleast : ∃ z : D, (Met).AtomicPart z b ∧
        ∀ y, (Met).AtomicPart y b → ¬ (Met).Edge e z y := hg.1.2.2.2 b hba
    obtain ⟨z,hz,hm⟩ := hleast
    obtain ⟨j,rfl,hj⟩ := (hb z).mp hz
    refine ⟨j.val,(markerIn_correct T E H K a _).mpr ⟨j,rfl,((hf j).mp hj).1⟩,
      ((hf j).mp hj).2,?_⟩
    intro y hy hpy
    obtain ⟨k,l,rfl,el,he⟩ := (graphChild_correct T E H K e y j.val).mp hy
    have eql : j = l := Subtype.ext el
    subst l
    exact hm (mk k) ((hb _).mpr ⟨k,rfl,(hf k).mpr ⟨
      ((core.relation_carrier (d := d) (e := e) (a := a) (b := a) hg.1.2.2.1 hd he)).2,hpy⟩⟩) he
  result_unique _ b := ⟨b,rfl,fun _ h => h⟩

theorem graph_value (core : Core (Met)) {d a e r : Aggregate T E H}
    (hd : (Met).Empty d) (hg : (Met).MarkerGraph d a e r) (i : N.Ordinal) (hi : (Met).AtomicPart (mk i) a) :
    ∃! x, (graphRecursion T E H K core hd hg).Value i.val x :=
  (graphRecursion T E H K core hd hg).value_exists T
    ((markerIn_correct T E H K a i.val).mpr ⟨i,rfl,hi⟩)

def rootValue (core : Core (Met)) {d a e r : Aggregate T E H}
    (hd : (Met).Empty d) (hg : (Met).MarkerGraph d a e r) (x : U) : Prop :=
  ∃ i : N.Ordinal, r = mk i ∧ (graphRecursion T E H K core hd hg).Value i.val x

theorem rootValue_defined (core : Core (Met)) {d a e r : Aggregate T E H}
    (hd : (Met).Empty d) (hg : (Met).MarkerGraph d a e r) : ExistsUnique (fun x : U => rootValue T E H K core hd hg x) := by
  obtain ⟨i,eq⟩ := (A).empty_iff.mp (hg.2 r hg.1.1)
  obtain ⟨x,hx,hu⟩ := graph_value T E H K core hd hg i (eq ▸ hg.1.1)
  refine ⟨x,⟨i,eq,hx⟩,?_⟩
  rintro y ⟨j,ej,hy⟩
  have eij := Sum.inl.inj ((A).single_injective (eq.symm.trans ej) :
    (Sum.inl i : Token T E H) = .inl j)
  exact hu y (eij.symm ▸ hy)

end
end RepresentedProfiles
end Mereology
