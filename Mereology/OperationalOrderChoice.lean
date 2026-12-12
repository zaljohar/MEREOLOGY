import Mereology.ClassOrderTypes
import Mereology.ReverseGlobalChoice
import Mereology.OperationalCoreRestriction

namespace Mereology.SetLikeClassOrder

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

open TwoSortedSetAxioms (ClassRelation)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1

variable (R : SetLikeClassOrder N) (T : TwoSortedSetAxioms N)

private def enumeration : ClassTemplate N [.set] :=
  ClassTemplate.ex .set (ClassTemplate.ex .set
    ((ClassTemplate.pair v2 v0 v1).conj (R.ordinalTypeSpec.at2 v1 v0)))

include T

private theorem enumeration_correct {g : Cl}
    (hg : ∀ x, N.inClass x g ↔ R.enumeration.holds (ClassTemplate.val1 N (s := .set) x))
    (i : N.Ordinal) (x : U) : ClassRelation N g i.val x ↔ R.HasType x i := by
  constructor
  · rintro ⟨p,hp,hpg⟩
    have h := (hg p).mp hpg
    simp only [enumeration, ClassTemplate.holds_ex, ClassTemplate.holds_conj, ClassTemplate.holds_pair,
      ClassTemplate.holds_at2, ClassTemplate.val1, TwoSortedModel.Valuation.push,
      TwoSortedModel.domain] at h
    obtain ⟨y,j,hpair,hj⟩ := h
    obtain ⟨rfl,rfl⟩ := T.orderedPair_coordinates hp hpair
    obtain ⟨k,he,hk⟩ := (R.ordinalTypeSpec_correct x i.val).mp hj
    exact (Subtype.ext he.symm : k = i) ▸ hk
  · intro h
    refine ⟨T.orderedPair i.val x,T.orderedPair_spec i.val x,(hg _).mpr ?_⟩
    simp only [enumeration, ClassTemplate.holds_ex, ClassTemplate.holds_conj, ClassTemplate.holds_pair,
      ClassTemplate.holds_at2, ClassTemplate.val1, TwoSortedModel.Valuation.push,
      TwoSortedModel.domain]
    exact ⟨x,i.val,T.orderedPair_spec i.val x,(R.ordinalTypeSpec_correct x i.val).mpr ⟨i,rfl,h⟩⟩

private theorem type_injective (hDomain : ∀ x, R.domain x) {x y : U} {i : N.Ordinal}
    (hx : R.HasType x i) (hy : R.HasType y i) : x = y := by
  rcases R.total (hDomain x) (hDomain y) with h | h | h
  · exact (T.mem_irrefl _ (R.type_increasing T h hx hy)).elim
  · exact h
  · exact (T.mem_irrefl _ (R.type_increasing T h hy hx)).elim

omit T
private def completedEnumeration (g : Cl) (fallback : U) : ClassTemplate N [.set,.set] :=
  let edge : ClassTemplate N [.set,.set] := (ClassTemplate.classRelation v0 v1 v2).fix (s := .class) g
  let missing : ClassTemplate N [.set] := ((edge.at2 v1 v0).ex .set).neg
  let eq : ClassTemplate N [.set] :=
    (ClassTemplate.atom (.setEq v0 v1)).fix (s := .set) fallback
  edge.disj ((missing.at1 v0).conj (eq.at1 v1))

private theorem completedEnumeration_correct (g : Cl) (fallback i x : U) :
    (completedEnumeration (N := N) g fallback).holds (ClassTemplate.val2 N (s := .set) (t := .set) i x) ↔
      ClassRelation N g i x ∨ (¬ ∃ y, ClassRelation N g i y) ∧ x = fallback := by
  simp only [completedEnumeration,ClassTemplate.holds_disj,ClassTemplate.holds_conj,
    ClassTemplate.holds_at1,ClassTemplate.holds_at2,ClassTemplate.holds_neg,ClassTemplate.holds_ex,
    ClassTemplate.holds_fix,ClassTemplate.holds_classRelation,ClassTemplate.holds_atom,
    ClassFormula.holds,ClassTemplate.val2,TwoSortedModel.Valuation.push,
    TwoSortedModel.domain]
  exact or_congr Iff.rfl (and_congr Iff.rfl eq_comm)

include T

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
/-- The ordinal order types of the initial segments of a represented,
set-like global well-order enumerate every set. -/
theorem globalChoice (hDomain : ∀ x, R.domain x) : N.GlobalChoice := by
  classical
  obtain ⟨g,hg⟩ := ClassTemplate.comprehension T R.enumeration
  have graph := R.enumeration_correct T hg
  have hu (i : N.Ordinal) (x y : U)
      (hx : ClassRelation N g i.val x) (hy : ClassRelation N g i.val y) : x = y :=
    R.type_injective T hDomain ((graph i x).mp hx) ((graph i y).mp hy)
  have total (i : N.Ordinal) : ∃ x, ClassRelation N g i.val x := by
    apply Classical.byContradiction
    intro hm
    have smaller (x : U) : ∃ j : N.Ordinal, N.mem j.val i.val ∧ ClassRelation N g j.val x := by
      obtain ⟨j,hj⟩ := R.hasType T x (hDomain x)
      rcases T.ordinalFrame.trichotomy j i with h | rfl | h
      · exact ⟨j,h,(graph j x).mpr hj⟩
      · exact (hm ⟨x,(graph j x).mpr hj⟩).elim
      · obtain ⟨y,_,hy⟩ := R.type_initial hj (j := i) h
        exact (hm ⟨y,(graph i y).mpr hy⟩).elim
    let f := completedEnumeration (N := N) g i.val
    have correct (j x : U) :
        f.formula.holds N ((f.values.push (s := .set) x).push (s := .set) j) ↔
          ClassRelation N g j x ∨ (¬ ∃ y, ClassRelation N g j y) ∧ x = i.val := by
      have ev : (ClassTemplate.val2 N (s := .set) (t := .set) j x).append f.values =
          ((f.values.push (s := .set) x).push (s := .set) j) := by
        funext s k
        cases k with
        | zero => rfl
        | succ k => cases k <;> rfl
      rw [← ev]
      exact completedEnumeration_correct (N := N) g i.val j x
    obtain ⟨s,hs⟩ := T.replacement f.formula f.values i.val
      (fun j _ => by
        by_cases h : ∃ x, ClassRelation N g j x
        · obtain ⟨x,hx⟩ := h
          exact ⟨x,(correct j x).mpr (.inl hx)⟩
        · exact ⟨i.val,(correct j i.val).mpr (.inr ⟨h,rfl⟩)⟩)
      (fun j x y hj hx hy => by
        rcases (correct j x).mp hx with hx | ⟨hn,rfl⟩
        · rcases (correct j y).mp hy with hy | ⟨hn,_⟩
          · exact hu ⟨j,T.ordinal_member i.property hj⟩ x y hx hy
          · exact (hn ⟨x,hx⟩).elim
        · rcases (correct j y).mp hy with hy | ⟨_,rfl⟩
          · exact (hn ⟨y,hy⟩).elim
          · rfl)
    obtain ⟨j,hj,hsj⟩ := smaller s
    exact T.mem_irrefl s ((hs s).mpr ⟨j.val,hj,(correct j.val s).mpr (.inl hsj)⟩)
  refine ⟨g,fun i => ?_,fun x => ?_⟩
  · obtain ⟨x,hx⟩ := total i
    exact ⟨x,hx,fun y hy => hu i y x hy hx⟩
  · obtain ⟨i,hi⟩ := R.hasType T x (hDomain x)
    exact ⟨i,(graph i x).mpr hi,fun j hj => R.type_unique T ((graph j x).mp hj) hi⟩

end Mereology.SetLikeClassOrder

namespace Mereology.Paired.CoreRestriction

universe u
variable {D : Type u} {M : Structure D} (T : BaseTheory M)
variable {d : Domain M} (hd : (model M).Empty d)

/-- Once a represented set-like order of every graph-quotient set is
available, its order types provide the Global Choice enumeration. -/
theorem quotient_globalChoice_of_order
    (R : SetLikeClassOrder ((core T).quotientModel hd)) (h : ∀ x, R.domain x) :
    ((core T).quotientModel hd).GlobalChoice :=
  R.globalChoice ((core T).quotient_axioms hd) h

end Mereology.Paired.CoreRestriction
