import Mereology.AmbientTreeBase
import Mereology.AmbientTreeTuples

namespace Mereology

universe u

namespace OrdinalFrame

variable {I : Type u} (O : OrdinalFrame I)

def numeral : Nat → I
  | 0 => O.zero
  | n+1 => O.succ (numeral n)

theorem numeral_injective : Function.Injective O.numeral := by
  intro n
  induction n with
  | zero =>
    intro m h
    cases m with
    | zero => rfl
    | succ m => exact (O.succ_ne_zero _ h.symm).elim
  | succ n ih =>
    intro m h
    cases m with
    | zero => exact (O.succ_ne_zero _ h).elim
    | succ m => exact congrArg Nat.succ (ih (O.succ_injective h))

theorem below_numeral {i : I} (n : Nat) :
    O.lt i (O.numeral n) ↔ ∃ m, m < n ∧ i = O.numeral m := by
  induction n with
  | zero => exact ⟨fun h => (O.zero_least i h).elim,
      fun ⟨m,hm,_⟩ => (Nat.not_lt_zero m hm).elim⟩
  | succ n ih =>
    rw [numeral,O.below_succ,ih]
    constructor
    · rintro (rfl | ⟨m,hm,rfl⟩)
      · exact ⟨n,by omega,rfl⟩
      · exact ⟨m,by omega,rfl⟩
    · rintro ⟨m,hm,rfl⟩
      by_cases he : m = n
      · exact Or.inl (congrArg O.numeral he)
      · exact Or.inr ⟨m,by omega,rfl⟩

theorem numeral_lt_limit {i : I} (hi : O.IsLimit i) (n : Nat) :
    O.lt (O.numeral n) i := by
  induction n with
  | zero =>
    rcases O.zero_min i with h | h
    · exact (O.limit_not_zero hi h).elim
    · exact h
  | succ n ih =>
    obtain ⟨j,hj,hji⟩ := hi.2 _ ih
    rcases O.trichotomy (O.succ (O.numeral n)) j with h | e | h
    · exact O.trans h hji
    · change O.lt (O.succ (O.numeral n)) i
      rw [e]
      exact hji
    · rcases (O.below_succ _ _).mp h with rfl | he
      · exact (O.irrefl _ hj).elim
      · exact (O.asymm hj he).elim

end OrdinalFrame

namespace TwoSortedSetAxioms

variable {U Cl : Type u} {N : TwoSortedModel U Cl} (T : TwoSortedSetAxioms N)

private def limitSpec : ClassTemplate N [.set] :=
  let nonempty : ClassTemplate N [.set,.set] := .atom (.setMem .zero (.succ .zero))
  let intermediate : ClassTemplate N [.set,.set,.set] :=
    (ClassTemplate.atom (.setMem .zero (.succ (.succ .zero)))).conj
      (.atom (.setMem (.succ .zero) .zero))
  (nonempty.ex .set).conj ((nonempty.imp (intermediate.ex .set)).all .set)

private theorem limitSpec_correct (i : N.Ordinal) :
    (limitSpec (N := N)).holds (ClassTemplate.val1 N i.val) ↔ T.ordinalFrame.IsLimit i := by
  simp only [limitSpec, ClassTemplate.holds_conj, ClassTemplate.holds_ex, ClassTemplate.holds_all,
    ClassTemplate.holds_imp, ClassTemplate.holds_atom, ClassFormula.holds,
    ClassTemplate.val1, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨⟨y,hy⟩,h⟩
    exact ⟨⟨⟨y,T.ordinal_member i.property hy⟩,hy⟩,fun j hj => by
      obtain ⟨z,hzi,hjz⟩ := h j.val hj
      exact ⟨⟨z,T.ordinal_member i.property hzi⟩,hjz,hzi⟩⟩
  · rintro ⟨⟨j,hj⟩,h⟩
    exact ⟨⟨j.val,hj⟩,fun y hy => by
      obtain ⟨z,hyz,hzi⟩ := h ⟨y,T.ordinal_member i.property hy⟩ hy
      exact ⟨z.val,hzi,hyz⟩⟩

theorem exists_least_nonzero_limit :
    ∃ i : N.Ordinal, T.ordinalFrame.IsLimit i ∧
      ∀ j : N.Ordinal, T.ordinalFrame.IsLimit j → j = i ∨ T.ordinalFrame.lt i j := by
  obtain ⟨i,hi,hm⟩ := ClassTemplate.ordinalPredicate_least T (limitSpec (N := N))
    ⟨T.ordinalFrame.firstLimit,(limitSpec_correct T _).mpr T.ordinalFrame.firstLimit_limit⟩
  refine ⟨i,(limitSpec_correct T i).mp hi,fun j hj => ?_⟩
  classical
  by_cases e : j = i
  · exact Or.inl e
  · exact Or.inr (hm j ((limitSpec_correct T j).mpr hj) e)

end TwoSortedSetAxioms

namespace AmbientProfileTrees

open OrdinalStages
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "K" => model T E H A
local notation "L" => Paired.Structure.toLanguageStructure (model T E H A)
local notation "mark" => marker T E H A

theorem marker_limit_iff {i : N.Ordinal} :
    LanguageStructure.Limit L (mark i) ↔ T.ordinalFrame.IsLimit i := by
  have he : LanguageStructure.Empty L (mark i) := ((type_iff_marker T E H A).mpr ⟨i,rfl⟩).1
  constructor
  · rintro ⟨_,⟨d,hd⟩,hc⟩
    obtain ⟨j,k,rfl,hk,hjk⟩ := below_markers T E H A hd
    obtain rfl := marker_injective T E H A hk
    refine ⟨⟨j,hjk⟩,fun b hb => ?_⟩
    obtain ⟨c,hbc,hci⟩ := hc (mark b) ((marker_below T E H A).mpr hb)
    obtain ⟨p,q,hp,rfl,hpq⟩ := below_markers T E H A hbc
    obtain rfl := marker_injective T E H A hp
    exact ⟨q,hpq,(marker_below T E H A).mp hci⟩
  · rintro ⟨⟨j,hj⟩,hc⟩
    refine ⟨he,⟨mark j,(marker_below T E H A).mpr hj⟩,fun b hb => ?_⟩
    obtain ⟨p,q,rfl,hq,hpq⟩ := below_markers T E H A hb
    obtain rfl := marker_injective T E H A hq
    obtain ⟨j,hpj,hjq⟩ := hc p hpq
    exact ⟨mark j,(marker_below T E H A).mpr hpj,(marker_below T E H A).mpr hjq⟩

theorem zero : (K).Zero (mark T.ordinalFrame.zero) := by
  refine ⟨(type_iff_marker T E H A).mpr ⟨_,rfl⟩,fun a ha => ?_⟩
  obtain ⟨i,rfl⟩ := (type_iff_marker T E H A).mp ha
  exact (T.ordinalFrame.zero_min i).imp (congrArg mark) (marker_below T E H A).mpr

theorem omega_of_least {i : N.Ordinal} (hi : T.ordinalFrame.IsLimit i)
    (hLeast : ∀ j : N.Ordinal, T.ordinalFrame.IsLimit j → j = i ∨ T.ordinalFrame.lt i j) :
    (K).Omega (mark i) := by
  refine ⟨(type_iff_marker T E H A).mpr ⟨i,rfl⟩,(marker_limit_iff T E H A).mpr hi,?_⟩
  intro a ha hl
  obtain ⟨j,rfl⟩ := (type_iff_marker T E H A).mp ha
  exact (hLeast j ((marker_limit_iff T E H A).mp hl)).imp (congrArg mark) (marker_below T E H A).mpr

theorem next_iff {i : N.Ordinal} {a : Aggregate T E H A} :
    (K).Next (mark i) a ↔ a = mark (T.ordinalFrame.succ i) := by
  constructor
  · rintro ⟨_,ht,hlt,hno⟩
    obtain ⟨j,rfl⟩ := (type_iff_marker T E H A).mp ht
    have hij := (marker_below T E H A).mp hlt
    rcases T.ordinalFrame.trichotomy j (T.ordinalFrame.succ i) with hj | e | hj
    · rcases (T.ordinalFrame.below_succ j i).mp hj with rfl | hj
      · exact (T.ordinalFrame.irrefl _ hij).elim
      · exact (T.ordinalFrame.asymm hij hj).elim
    · exact congrArg mark e
    · exact (hno ⟨mark (T.ordinalFrame.succ i),(type_iff_marker T E H A).mpr ⟨_,rfl⟩,
        (marker_below T E H A).mpr (T.ordinalFrame.lt_succ i),(marker_below T E H A).mpr hj⟩).elim
  · rintro rfl
    refine ⟨(type_iff_marker T E H A).mpr ⟨_,rfl⟩,(type_iff_marker T E H A).mpr ⟨_,rfl⟩,
      (marker_below T E H A).mpr (T.ordinalFrame.lt_succ i),?_⟩
    rintro ⟨a,ha,hia,has⟩
    obtain ⟨j,rfl⟩ := (type_iff_marker T E H A).mp ha
    have hij := (marker_below T E H A).mp hia
    rcases (T.ordinalFrame.below_succ j i).mp ((marker_below T E H A).mp has) with rfl | hj
    · exact T.ordinalFrame.irrefl _ hij
    · exact T.ordinalFrame.asymm hij hj

noncomputable def finiteIndices (i : N.Ordinal) (hi : T.ordinalFrame.IsLimit i) :
    AmbientTreeAggregates.FiniteIndices (labels T E H A) (mark i) where
  token n := (markerCoding T E H A).marker (T.ordinalFrame.numeral n)
  valid n := (markerCoding T E H A).tree _
  injective := fun {_ _} h => T.ordinalFrame.numeral_injective ((markerCoding T E H A).injective h)
  index n := by
    rw [← copied_single T E H A (.inl (T.ordinalFrame.numeral n))]
    exact ⟨(type_iff_marker T E H A).mpr ⟨_,rfl⟩,
      (marker_below T E H A).mpr (T.ordinalFrame.numeral_lt_limit hi n)⟩
  next n j := by
    rw [← copied_single T E H A (.inl (T.ordinalFrame.numeral n)),
      ← copied_single T E H A (.inl (T.ordinalFrame.numeral (n+1)))]
    exact next_iff T E H A
  below n a ha := by
    obtain ⟨j,rfl⟩ := (type_iff_marker T E H A).mp ha.1
    rw [← copied_single T E H A (.inl (T.ordinalFrame.numeral n))]
    refine (marker_below T E H A).trans ((T.ordinalFrame.below_numeral n).trans ?_)
    exact exists_congr fun m => and_congr Iff.rfl ⟨fun h => by
      rw [← copied_single T E H A (.inl (T.ordinalFrame.numeral m))]
      exact congrArg mark h,fun h => by
      rw [← copied_single T E H A (.inl (T.ordinalFrame.numeral m))] at h
      exact marker_injective T E H A h⟩

end AmbientProfileTrees
end Mereology
