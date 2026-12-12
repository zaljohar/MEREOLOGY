import Mereology.GraphAxioms
import Mereology.OrdinalReverse

namespace Mereology
open OrdinalStages
open OrdinalStages

universe u v
variable {I : Type u} {U Cl : Type v} {N : TwoSortedModel U Cl}
variable {O : OrdinalFrame I} {C : PayloadCodes I U O}

/-- An ordinal presentation in an ambient two-sorted set model. The
members of a represented ordinal are precisely its strict predecessors. -/
structure OrdinalPresentation (N : TwoSortedModel U Cl) (O : OrdinalFrame I) where
  ord : I → U
  mem_ord : ∀ i j, N.mem (ord i) (ord j) ↔ O.lt i j
  ord_members : ∀ i x, N.mem x (ord i) → ∃ j, x = ord j

namespace OrdinalPresentation

variable (V : OrdinalPresentation N O) (T : TwoSortedSetAxioms N)

private def classParameter (c : Cl) : N.Valuation [.class] := by
  intro t i
  cases i with
  | zero => exact c
  | succ j => cases j

private def classMember : ClassFormula [.set,.class] :=
  .classMem .zero (.succ .zero)

include T

/-- Every nonempty represented class of grades has a least grade.
A bounded slice is a set by Separation, and Foundation applies to it. -/
theorem class_least (c : Cl) (h : ∃ i, N.inClass (V.ord i) c) :
    ∃ i, N.inClass (V.ord i) c ∧
      ∀ j, N.inClass (V.ord j) c → j ≠ i → O.lt i j := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨z,hz⟩ := T.separation classMember (classParameter c) (V.ord (O.succ i))
  change ∀ x, N.mem x z ↔ N.mem x (V.ord (O.succ i)) ∧ N.inClass x c at hz
  have hzi := (hz (V.ord i)).mpr ⟨(V.mem_ord i _).mpr (O.lt_succ i),hi⟩
  obtain ⟨y,hy,hmin⟩ := T.foundation z ⟨V.ord i,hzi⟩
  obtain ⟨j,rfl⟩ := V.ord_members _ y ((hz y).mp hy).1
  refine ⟨j,((hz _).mp hy).2,?_⟩
  intro k hk hn
  rcases O.trichotomy j k with hjk | e | hkj
  · exact hjk
  · exact (hn e.symm).elim
  · have hbound := O.trans hkj ((V.mem_ord _ _).mp ((hz _).mp hy).1)
    have hkz := (hz (V.ord k)).mpr ⟨(V.mem_ord _ _).mpr hbound,hk⟩
    exact (hmin (V.ord k) hkz ((V.mem_ord _ _).mpr hkj)).elim

theorem predicate_least {p : I → Prop} (h : ∃ i, p i)
    (represented : ∃ c, ∀ i, N.inClass (V.ord i) c ↔ p i) :
    ∃ i, p i ∧ ∀ j, p j → j ≠ i → O.lt i j := by
  obtain ⟨c,hc⟩ := represented
  obtain ⟨j,hj⟩ := h
  obtain ⟨i,hi,hmin⟩ := V.class_least T c ⟨j,(hc j).mpr hj⟩
  exact ⟨i,(hc i).mp hi,fun j hj => hmin j ((hc j).mpr hj)⟩

end OrdinalPresentation

namespace HistoryAlgebra

variable (A : HistoryAlgebra C) (S : PrivateStages U O)
variable (V : OrdinalPresentation N O) (T : TwoSortedSetAxioms N)

/-- The class representations needed by the internal recursion. These
are the specific formulas to be supplied by the coding of the ambient
class model. No condition quantifies over arbitrary predicates on grades. -/
structure ClassRepresentations where
  missing : ∃ c : Cl, ∀ i, N.inClass (V.ord i) c ↔ ¬ ∃ h, A.Good S i h
  disagreement : ∀ i j h k, ∃ c : Cl, ∀ l, N.inClass (V.ord l) c ↔
    O.Through l i ∧ O.Through l j ∧ A.output S l h ≠ A.output S l k
  historyGraph : ∃ c : Cl, ∀ j h, TwoSortedSetAxioms.ClassRelation N c (V.ord j) h ↔
    A.Good S j h

include T

/-- The abstract history principles follow from Foundation, Separation,
Class Replacement and Union once the three displayed classes are
represented in the ambient model. -/
theorem principles_of_classes (E : A.ClassRepresentations S V)
    (code : PotentialLabel I U → U)
    (hcode : ∀ q p, C.mem q p ↔ N.mem (code q) p) :
    A.HistoryPrinciples S where
  leastDisagreement := by
    intro i j h k _ _ hex
    obtain ⟨l,⟨hli,hlj,hd⟩,hmin⟩ := V.predicate_least T hex
      (E.disagreement i j h k)
    refine ⟨l,hli,hlj,hd,?_⟩
    intro m hml
    apply Classical.byContradiction
    intro hm
    have hne : m ≠ l := fun e => O.irrefl l (e ▸ hml)
    exact O.asymm hml (hmin m
      ⟨O.through_of_lt_through hml hli,O.through_of_lt_through hml hlj,hm⟩ hne)
  leastMissing := by
    intro hex
    obtain ⟨l,hl,hmin⟩ := V.predicate_least T hex E.missing
    refine ⟨l,hl,?_⟩
    intro m hml
    apply Classical.byContradiction
    intro hm
    exact O.asymm hml (hmin m hm (fun e => O.irrefl l (e ▸ hml)))
  mergeEarlier := by
    intro i hUnique
    obtain ⟨c,hc⟩ := E.historyGraph
    have hT (x : U) (hx : N.mem x (V.ord i)) :
        ∃ y, TwoSortedSetAxioms.ClassRelation N c x y := by
      obtain ⟨j,rfl⟩ := V.ord_members i x hx
      obtain ⟨h,hh,_⟩ := hUnique j ((V.mem_ord j i).mp hx)
      exact ⟨h,(hc j h).mpr hh⟩
    have hU (x y z : U) (hx : N.mem x (V.ord i))
        (hy : TwoSortedSetAxioms.ClassRelation N c x y)
        (hz : TwoSortedSetAxioms.ClassRelation N c x z) : y = z := by
      obtain ⟨j,rfl⟩ := V.ord_members i x hx
      obtain ⟨h,_,hu⟩ := hUnique j ((V.mem_ord j i).mp hx)
      exact (hu y ((hc j y).mp hy)).trans (hu z ((hc j z).mp hz)).symm
    obtain ⟨r,hr⟩ := T.classReplacement c (V.ord i) hT hU
    obtain ⟨prior,hprior⟩ := T.union r
    refine ⟨prior,?_⟩
    intro q
    rw [hcode,hprior]
    constructor
    · rintro ⟨p,hp,hq⟩
      obtain ⟨x,hx,hp⟩ := (hr p).mp hp
      obtain ⟨j,rfl⟩ := V.ord_members i x hx
      exact ⟨j,(V.mem_ord j i).mp hx,p,(hc j p).mp hp,(hcode q p).mpr hq⟩
    · rintro ⟨j,hji,p,hp,hq⟩
      exact ⟨p,(hr p).mpr ⟨V.ord j,(V.mem_ord j i).mpr hji,(hc j p).mpr hp⟩,
        (hcode q p).mp hq⟩

omit T in
/-- The reverse model with the class-theoretic derivation of the history
principles. The supplied representations identify the ambient codes. -/
theorem reverse_full_model_of_classes
    (T : TwoSortedSetAxioms N) (E : A.ClassRepresentations S V)
    (code : PotentialLabel I U → U)
    (hcode : ∀ q p, C.mem q p ↔ N.mem (code q) p)
    (R : ProfileAggregates (profileFrame (A.hierarchy S
      (A.principles_of_classes S V T E code hcode))) D)
    (K : AmbientClassOperations R) (hSucc : S.SuccessorTags) (hEnabled : S.enabled = true) : Nonempty (FullTheory R.structureOf) :=
  reverse_full_model_from_histories A (A.principles_of_classes S V T E code hcode) R K hSucc hEnabled

end HistoryAlgebra
end Mereology
