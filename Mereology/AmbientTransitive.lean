import Mereology.AmbientRecursion

namespace Mereology

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

open ClassTemplate (val1 val2 val3)
open TwoSortedSetAxioms (ClassRelation)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4

namespace AmbientTransitive

private def node (w : U) : ClassTemplate N [.set] :=
  (ClassTemplate.atom (.setMem v1 v0)).fix (s := .set) w

private def edge (w : U) : ClassTemplate N [.set,.set] :=
  (((ClassTemplate.atom (.setMem v1 v0)).conj (.atom (.setMem v2 v0))).conj
    (.atom (.successorSpec v1 v2))).fix (s := .set) w

@[simp] private theorem holds_node (w a : U) :
    (node (N := N) w).holds (val1 N (s := .set) a) ↔ N.mem a w := by
  simp only [node,ClassTemplate.holds_fix,ClassTemplate.holds_atom,ClassFormula.holds,
    val1,TwoSortedModel.Valuation.push]

@[simp] private theorem holds_edge (w a b : U) :
    (edge (N := N) w).holds (val2 N (s := .set) (t := .set) a b) ↔
      N.mem a w ∧ N.mem b w ∧ N.SuccessorSet a b := by
  simp only [edge,ClassTemplate.holds_fix,ClassTemplate.holds_conj,
    ClassTemplate.holds_atom,ClassFormula.holds,val2,TwoSortedModel.Valuation.push]
  exact and_assoc

private def result (z : U) : ClassTemplate N [.set,.set,.set] :=
  let one : ClassTemplate N [.set,.set,.set,.set,.set] :=
    (((ClassTemplate.atom (.setMem v0 v4)).conj (.atom (.setMem v1 v0))).ex .set)
  let two : ClassTemplate N [.set,.set,.set,.set,.set] :=
    ((((ClassTemplate.atom (.setMem v1 v5)).conj
      ((ClassTemplate.atom (.setMem v0 v1)).conj (.atom (.setMem v2 v0)))).ex .set).ex .set)
  ((((ClassTemplate.atom (.setMem v0 v4)).iff
    ((ClassTemplate.atom (.setEq v0 v1)).disj (one.disj two))).all .set).fix (s := .set) z)

private theorem holds_result (z x b y : U) :
    (result (N := N) z).holds (val3 N (s := .set) (t := .set) (k := .set) x b y) ↔
      ∀ t, N.mem t y ↔ t = z ∨
        (∃ c, N.mem c b ∧ N.mem t c) ∨
        (∃ c, ∃ d, N.mem c b ∧ N.mem d c ∧ N.mem t d) := by
  simp only [result,ClassTemplate.holds_fix,ClassTemplate.holds_all,ClassTemplate.holds_iff,
    ClassTemplate.holds_disj,ClassTemplate.holds_conj,ClassTemplate.holds_ex,
    ClassTemplate.holds_atom,ClassFormula.holds,val3,TwoSortedModel.Valuation.push,
    TwoSortedModel.domain]

variable (T : TwoSortedSetAxioms N)

include T in
private theorem result_exists (z x b : U) :
    ∃! y, (result (N := N) z).holds (val3 N (s := .set) (t := .set) (k := .set) x b y) := by
  obtain ⟨p,hp⟩ := T.union b
  obtain ⟨q,hq⟩ := T.union p
  obtain ⟨r,hr⟩ := T.pairing p q
  obtain ⟨s,hs⟩ := T.union r
  obtain ⟨e,he⟩ := T.pairing z z
  obtain ⟨f,hf⟩ := T.pairing e s
  obtain ⟨y,hy⟩ := T.union f
  have spec (t : U) : N.mem t y ↔ t = z ∨
      (∃ c, N.mem c b ∧ N.mem t c) ∨
        (∃ c, ∃ d, N.mem c b ∧ N.mem d c ∧ N.mem t d) := by
    constructor
    · intro h
      obtain ⟨k,hk,h⟩ := (hy t).mp h
      rcases (hf k).mp hk with rfl | rfl
      · exact Or.inl (((he t).mp h).elim id id)
      · obtain ⟨k,hk,h⟩ := (hs t).mp h
        rcases (hr k).mp hk with rfl | rfl
        · exact Or.inr (Or.inl ((hp t).mp h))
        · obtain ⟨c,hcp,h⟩ := (hq t).mp h
          obtain ⟨d,hdb,hdc⟩ := (hp c).mp hcp
          exact Or.inr (Or.inr ⟨d,c,hdb,hdc,h⟩)
    · intro h
      apply (hy t).mpr
      rcases h with rfl | h | ⟨c,d,hc,hd,ht⟩
      · exact ⟨e,(hf e).mpr (Or.inl rfl),(he t).mpr (Or.inl rfl)⟩
      · exact ⟨s,(hf s).mpr (Or.inr rfl),(hs t).mpr ⟨p,(hr p).mpr (Or.inl rfl),(hp t).mpr h⟩⟩
      · exact ⟨s,(hf s).mpr (Or.inr rfl),(hs t).mpr
          ⟨q,(hr q).mpr (Or.inr rfl),(hq t).mpr ⟨d,(hp d).mpr ⟨c,hc,hd⟩,ht⟩⟩⟩
  exact ⟨y,(holds_result z x b y).mpr spec,fun y' h =>
    T.extensionality y' y (fun t => ((holds_result z x b y').mp h t).trans (spec t).symm)⟩

private def closureRecursion (w z : U) (hw : N.OrdinalSet w) : AmbientRecursion N where
  node := node w
  edge := edge w
  result := result z
  edge_nodes a b h := by
    obtain ⟨ha,hb,_⟩ := (holds_edge w a b).mp h
    exact ⟨(holds_node w a).mpr ha,(holds_node w b).mpr hb⟩
  children x _ := by
    classical
    by_cases h : ∃ y, (edge (N := N) w).holds (val2 N (s := .set) (t := .set) y x)
    · obtain ⟨y,hy⟩ := h
      obtain ⟨b,hb⟩ := T.pairing y y
      refine ⟨b,fun a => (hb a).trans ⟨fun e => (e.elim id id).symm ▸ hy,fun ha => ?_⟩⟩
      obtain ⟨_,_,hs⟩ := (holds_edge w a x).mp ha
      obtain ⟨_,_,ht⟩ := (holds_edge w y x).mp hy
      rcases (ht a).mp ((hs a).mpr (Or.inr rfl)) with e | e
      · rcases (hs y).mp ((ht y).mpr (Or.inr rfl)) with d | d
        · exact (T.mem_asymm e d).elim
        · exact Or.inl d.symm
      · exact Or.inl e
    · obtain ⟨b,hb⟩ := T.empty
      exact ⟨b,fun a => ⟨fun ha => (hb a ha).elim,fun ha => (h ⟨a,ha⟩).elim⟩⟩
  least p hex := by
    obtain ⟨x,hx,hpx⟩ := hex
    let f := (node w).conj p
    have hf (a : U) : f.holds (val1 N (s := .set) a) ↔ N.mem a w ∧ p.holds (val1 N (s := .set) a) := by
      exact (ClassTemplate.holds_conj ..).trans (and_congr (holds_node w a) Iff.rfl)
    obtain ⟨i,hi,hmin⟩ := ClassTemplate.ordinalPredicate_least T f
      ⟨⟨x,T.ordinal_member hw ((holds_node w x).mp hx)⟩,(hf x).mpr ⟨(holds_node w x).mp hx,hpx⟩⟩
    refine ⟨i.val,(holds_node w i.val).mpr ((hf i.val).mp hi).1,((hf i.val).mp hi).2,?_⟩
    intro y hy hp
    obtain ⟨hyw,_,hs⟩ := (holds_edge w y i.val).mp hy
    let j : N.Ordinal := ⟨y,T.ordinal_member hw hyw⟩
    have hji : N.mem j.val i.val := (hs y).mpr (Or.inr rfl)
    have hn : j ≠ i := fun e => T.mem_irrefl i.val (e ▸ hji)
    exact T.mem_asymm hji (hmin j ((hf y).mpr ⟨hyw,hp⟩) hn)
  result_unique := result_exists T z

include T in
/-- Every source set lies in a transitive set. Iterating adjoining
members through an inductive ordinal suffices, with the iteration
and its image constructed internally. -/
theorem exists_transitive_container (z : U) :
    ∃ a : U, N.mem z a ∧ ∀ x y, N.mem x y → N.mem y a → N.mem x a := by
  obtain ⟨w,hwo,hwi⟩ := T.ordinal_limit_exists
  let R := closureRecursion T w z hwo
  obtain ⟨F,hF,total,_⟩ := R.solution T
  have dom (i : U) (hi : N.mem i w) : R.Node i := (holds_node w i).mpr hi
  obtain ⟨r,hr⟩ := T.classReplacement F w
    (fun i hi => (total i (dom i hi)).imp fun _ => And.left)
    (fun x y z hx hy hz =>
      let h := (total x (dom x hx)).choose_spec.2
      (h y hy).trans (h z hz).symm)
  obtain ⟨a,ha⟩ := T.union r
  obtain ⟨i,hi,_⟩ := hwi.1
  obtain ⟨v,hv,_⟩ := total i (dom i hi)
  obtain ⟨_,_,_,_,hvr⟩ := hF i v hv
  refine ⟨a,(ha z).mpr ⟨v,(hr v).mpr ⟨i,hi,hv⟩,
    ((holds_result ..).mp hvr z).mpr (Or.inl rfl)⟩,?_⟩
  intro x y hxy hya
  obtain ⟨v,hvr,hyv⟩ := (ha y).mp hya
  obtain ⟨i,hi,hiv⟩ := (hr v).mp hvr
  obtain ⟨j,hj,hs⟩ := hwi.2 i hi
  obtain ⟨v',hv',_⟩ := total j (dom j hj)
  obtain ⟨_,_,b,hb,hr'⟩ := hF j v' hv'
  have hh : R.Child i j := (holds_edge w i j).mpr ⟨hi,hj,hs⟩
  exact (ha x).mpr ⟨v',(hr v').mpr ⟨j,hj,hv'⟩,
    ((holds_result ..).mp hr' x).mpr (Or.inr (Or.inr ⟨v,y,(hb v).mpr ⟨i,hh,hiv⟩,hyv,hxy⟩))⟩

end AmbientTransitive
end Mereology
