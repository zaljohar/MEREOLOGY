import Mereology.AmbientTreeInterpretation
import Mereology.AmbientTupleSyntax

namespace Mereology.AmbientProfileTrees

open OrdinalStages
open ClassTemplate (val1 val2 val3)

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "K" => model T E H A
local notation "P" => leaves T E H A
local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4

private def elem (x : Variable .set Γ) (C : Variable .class Γ) : ClassTemplate N Γ :=
  .atom (.classMem x C)
private def mem (x y : Variable .set Γ) : ClassTemplate N Γ := .atom (.setMem x y)

@[simp] private theorem holds_elem (x : Variable .set Γ) (C : Variable .class Γ)
    (v : N.Valuation Γ) : (elem x C).holds v ↔ N.inClass (v .set x) (v .class C) :=
  ClassTemplate.holds_atom ..

@[simp] private theorem holds_mem (x y : Variable .set Γ) (v : N.Valuation Γ) :
    (mem x y).holds v ↔ N.mem (v .set x) (v .set y) := ClassTemplate.holds_atom ..

/-- The stage domain guard in the ambient class language. -/
noncomputable def stageDomain (bound : U) : ClassTemplate N [.class] :=
  let body : ClassTemplate N [.set,.set,.class] := (elem v0 v2).imp (mem v0 v1)
  ((interpretation T E H A).domain.conj ((body.all .set).fix (s := .set) bound))

theorem stageDomain_correct {t : Aggregate T E H A} {bound : U}
    (hs : ∀ X, (K).Stage t X ↔ ∀ x, AmbientTreeAggregates.covers T P X x → N.mem x bound)
    (C : Cl) : (stageDomain T E H A bound).holds (val1 N (s := .class) C) ↔
      ∃ X : Aggregate T E H A, X.val = C ∧ (K).Stage t X := by
  simp only [stageDomain, ClassTemplate.holds_conj, ClassTemplate.holds_all,
    ClassTemplate.holds_fix, ClassTemplate.holds_imp, holds_elem, holds_mem,
    val1, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨hc,h⟩
    obtain ⟨X,rfl⟩ := ((interpretation T E H A).domain_correct C).mp hc
    exact ⟨X,rfl,(hs X).mpr h⟩
  · rintro ⟨X,rfl,hX⟩
    exact ⟨((interpretation T E H A).domain_correct _).mpr ⟨X,rfl⟩,(hs X).mp hX⟩

/-- Relational decoder for a raw code token and a stage class. -/
noncomputable def decoder (bound : U) (I B : Aggregate T E H A) :
    ClassTemplate N [.set,.class] :=
  let bit : ClassTemplate N [.set,.set,.class,.class,.set,.class] :=
    ((AmbientFiniteTrees.branchGraph T).at3 v4 v1 v0).conj (elem v0 v2)
  let atAtom : ClassTemplate N [.set,.class,.class,.set,.class] :=
    ((AmbientFiniteTrees.treeSpec T P).at1 v0).imp
      ((elem v0 v4).iff (bit.ex .set))
  let body : ClassTemplate N [.class,.class,.set,.class] :=
    (((stageDomain T E H A bound).at1 v3).conj (elem v2 v1)).conj (atAtom.all .set)
  ((body.fix (s := .class) B.val).fix (s := .class) I.val)

theorem decoder_correct {t : Aggregate T E H A} {bound : U}
    (hs : ∀ X, (K).Stage t X ↔ ∀ x, AmbientTreeAggregates.covers T P X x → N.mem x bound)
    (I B : Aggregate T E H A) {a : U} (ha : AmbientFiniteTrees.Tree T P a) (C : Cl) :
    (decoder T E H A bound I B).holds (val2 N (s := .set) (t := .class) a C) ↔
      ∃ X : Aggregate T E H A, X.val = C ∧
        (K).Decode t I B (AmbientTreeAggregates.singleton T P ha) X := by
  simp only [decoder, ClassTemplate.holds_fix, ClassTemplate.holds_conj, ClassTemplate.holds_all,
    ClassTemplate.holds_imp, ClassTemplate.holds_iff, ClassTemplate.holds_ex, ClassTemplate.holds_at1,
    ClassTemplate.holds_at3, holds_elem, val2, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  have hBit (x : U) (hx : AmbientFiniteTrees.Tree T P x) :
      (∃ p, (AmbientFiniteTrees.branchGraph T).holds (val3 N a x p) ∧ N.inClass p B.val) ↔
        (K).Edge B (AmbientTreeAggregates.singleton T P ha) (AmbientTreeAggregates.singleton T P hx) := by
    refine Iff.trans ?_ (AmbientTreeAggregates.edge_iff (labels T E H A) ha hx).symm
    exact ⟨fun ⟨p,hp,h⟩ => (AmbientFiniteTrees.branchGraph_correct T a x p).mp hp ▸ h,
      fun h => ⟨_,(AmbientFiniteTrees.branchGraph_correct T a x _).mpr rfl,h⟩⟩
  constructor
  · rintro ⟨⟨hC,hI⟩,h⟩
    obtain ⟨X,rfl,hX⟩ := (stageDomain_correct T E H A hs C).mp hC
    refine ⟨X,rfl,⟨(AmbientTreeAggregates.singleton_atomicPart (labels T E H A) ha).mpr hI,hX,?_⟩⟩
    intro d
    constructor
    · intro hd
      obtain ⟨x,hx,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) hd.1
      have hm := (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) hx).mp hd
      exact (hBit x hx).mp
        ((h x ((AmbientFiniteTrees.treeSpec_correct T _ x).mpr hx)).mp hm)
    · intro hd
      obtain ⟨p,hp,hpPart⟩ := hd
      have hSingle : ∃ x, ∃ hx : AmbientFiniteTrees.Tree T P x,
          d = AmbientTreeAggregates.singleton T P hx := by
        obtain ⟨_,r,_,hr,_⟩ := hp
        have hTree : AmbientFiniteTrees.Tree T P r := d.property.2 r ((hr r).mpr rfl)
        exact ⟨r,hTree,AmbientTreeAggregates.ext T P (fun y => (hr y).trans
          (AmbientTreeAggregates.singleton_covers T P hTree y).symm)⟩
      obtain ⟨x,hx,e⟩ := hSingle
      subst d
      exact (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) hx).mpr
        ((h x ((AmbientFiniteTrees.treeSpec_correct T _ x).mpr hx)).mpr ((hBit x hx).mpr ⟨p,hp,hpPart⟩))
  · rintro ⟨X,rfl,⟨hI,hX,h⟩⟩
    refine ⟨⟨(stageDomain_correct T E H A hs X.val).mpr ⟨X,rfl,hX⟩,
      (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) ha).mp hI⟩,?_⟩
    intro x hx
    have ht := (AmbientFiniteTrees.treeSpec_correct T _ x).mp hx
    exact (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) ht).symm.trans
      ((h _).trans (hBit x ht).symm)

/-- Read a slot from an assignment tree and decode it to a stage class. -/
noncomputable def slot (bound : U) (I B : Aggregate T E H A) (n : Nat) :
    ClassTemplate N [.set,.class] :=
  (((AmbientTreeAggregates.positionSpec T n).at2 v1 v0).conj
    ((decoder T E H A bound I B).at2 v0 v2)).ex .set

theorem slot_correct {t : Aggregate T E H A} {bound : U}
    (hs : ∀ X, (K).Stage t X ↔ ∀ x, AmbientTreeAggregates.covers T P X x → N.mem x bound)
    (I B : Aggregate T E H A) {z : U} (xs : List U) (n : Nat) (hn : n < xs.length)
    (hx : AmbientFiniteTrees.Tree T P xs[n]) (C : Cl) :
    (slot T E H A bound I B n).holds (val2 N (s := .set) (t := .class)
      (AmbientTreeAggregates.tuple (T := T) z xs) C) ↔
      ∃ X : Aggregate T E H A, X.val = C ∧
        (K).Decode t I B (AmbientTreeAggregates.singleton T P hx) X := by
  simp only [slot, ClassTemplate.holds_ex, ClassTemplate.holds_conj, ClassTemplate.holds_at2,
    val2, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨x,h,hDec⟩
    obtain rfl := (AmbientTreeAggregates.positionSpec_correct T z xs n hn x).mp h
    exact (decoder_correct T E H A hs I B hx C).mp hDec
  · intro h
    exact ⟨xs[n],(AmbientTreeAggregates.positionSpec_correct T z xs n hn _).mpr rfl,
      (decoder_correct T E H A hs I B hx C).mpr h⟩

theorem value_iff_decoded_slot {w t I B R : Aggregate T E H A}
    (J : AmbientTreeAggregates.FiniteIndices (labels T E H A) w)
    (xs : List U) (n : Nat) (hn : n < xs.length) (hx : AmbientFiniteTrees.Tree T P xs[n])
    (hEntry : ∀ a, (K).Entry R (AmbientTreeAggregates.singleton T P (J.valid n))
      (AmbientTreeAggregates.singleton T P (J.valid (n+1))) a ↔
      ∃ h : AmbientFiniteTrees.Tree T P xs[n], a = AmbientTreeAggregates.singleton T P h)
    (X : Aggregate T E H A) :
    (K).Value t w I B R (AmbientTreeAggregates.singleton T P (J.valid n)) X ↔
      (K).Decode t I B (AmbientTreeAggregates.singleton T P hx) X := by
  constructor
  · rintro ⟨j,a,_,hNext,hAt,hDec⟩
    obtain rfl := (J.next n j).mp hNext
    obtain ⟨_,rfl⟩ := (hEntry a).mp hAt
    exact hDec
  · intro h
    exact ⟨_,_,J.index n,(J.next n _).mpr rfl,(hEntry _).mpr ⟨hx,rfl⟩,h⟩

end Mereology.AmbientProfileTrees
