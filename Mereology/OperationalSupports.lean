import Mereology.OperationalNames
import Mereology.Definability

namespace Mereology.Paired

universe u
variable {D : Type u} (M : Structure D)

namespace Structure

/-- Equality of atomic supports with a prescribed unary relation. -/
def HasSupport (R : D) (p : D → Prop) : Prop :=
  ∀ a, M.toLanguageStructure.AtomicPart a R ↔ p a

def SupportUnion (A B R : D) : Prop :=
  M.HasSupport R (fun a => M.toLanguageStructure.AtomicPart a A ∨
    M.toLanguageStructure.AtomicPart a B)

def SupportIntersection (A B R : D) : Prop :=
  M.HasSupport R (fun a => M.toLanguageStructure.AtomicPart a A ∧
    M.toLanguageStructure.AtomicPart a B)

def SupportDifference (A B R : D) : Prop :=
  M.HasSupport R (fun a => M.toLanguageStructure.AtomicPart a A ∧
    ¬ M.toLanguageStructure.AtomicPart a B)

/-- Ordered product is represented by primitive pair atoms. -/
def SupportProduct (A B R : D) : Prop :=
  M.HasSupport R (fun p => ∃ a b, M.toLanguageStructure.AtomicPart a A ∧
    M.toLanguageStructure.AtomicPart b B ∧ M.pair a b p)

/-- Domain of a represented edge relation, omitting all non-edge atoms. -/
def EdgeDomain (R A : D) : Prop :=
  M.HasSupport A (fun a => ∃ b, M.Edge R a b)

/-- Flatten a collection of aggregates by fusing their supports. -/
def MemberSupportUnion (A R : D) : Prop :=
  M.HasSupport R (fun a => ∃ X, M.toLanguageStructure.Member X A ∧
    M.toLanguageStructure.AtomicPart a X)

/-- Reverse the edges of a relation. -/
def EdgeConverse (R S : D) : Prop :=
  M.HasSupport S (fun p => ∃ a b, M.Edge R a b ∧ M.pair b a p)

/-- Join on the middle coordinate and project it away. -/
def EdgeComposition (R S U : D) : Prop :=
  M.HasSupport U (fun p => ∃ a b c, M.Edge R a b ∧ M.Edge S b c ∧ M.pair a c p)

end Structure

namespace BaseTheory

variable {M} (T : BaseTheory M)
include T

theorem support_exists_unique {p : D → Prop} (hp : ∀ a, p a → M.toLanguageStructure.Atom a)
    {Targ : D → Prop} (h : ∀ a, Targ a ↔ p a) (hn : ∃ a, p a)
    (code : ∃ f : Formula, ∃ v : Nat → D, ∀ a, f.realize M (assign v 0 a) ↔ Targ a) :
    ∃! R, M.HasSupport R p := by
  obtain ⟨f,v,hf⟩ := code
  have corr (a : D) := (hf a).trans (h a)
  obtain ⟨a,ha⟩ := hn
  obtain ⟨R,hR⟩ := T.atomicComprehension f v ⟨a,hp a ha,(corr a).mpr ha⟩
  have eq : M.HasSupport R p := fun a => (hR a).trans
    ⟨fun h => (corr a).mp h.2, fun h => ⟨hp a h,(corr a).mpr h⟩⟩
  exact ⟨R,eq,fun S hS => T.atomicExtensionality fun a => (hS a).trans (eq a).symm⟩

private theorem original_support {p : D → Prop} (hp : ∀ a, p a → M.toLanguageStructure.Atom a)
    (hn : ∃ a, p a) (h : Definable₁ M.toLanguageStructure p) :
    ∃! R, M.HasSupport R p := by
  obtain ⟨f,v,hf⟩ := h
  exact T.support_exists_unique hp (fun _ => Iff.rfl) hn
    ⟨Formula.ofOriginal f,v,fun a => (Formula.ofOriginal_correct f _).trans (hf a).symm⟩

theorem support_union (A B : D) : ∃! R, M.SupportUnion A B R := by
  obtain ⟨a,ha⟩ := T.atomicity A
  apply T.original_support (fun _ h => h.elim And.left And.left) ⟨a,Or.inl ha⟩
  first_order

theorem support_intersection (A B : D)
    (h : ∃ a, M.toLanguageStructure.AtomicPart a A ∧ M.toLanguageStructure.AtomicPart a B) :
    ∃! R, M.SupportIntersection A B R := by
  apply T.original_support (fun _ h => h.1.1) h
  first_order

theorem support_difference (A B : D)
    (h : ∃ a, M.toLanguageStructure.AtomicPart a A ∧ ¬ M.toLanguageStructure.AtomicPart a B) :
    ∃! R, M.SupportDifference A B R := by
  apply T.original_support (fun _ h => h.1.1) h
  first_order

theorem support_product (A B : D) : ∃! R, M.SupportProduct A B R := by
  obtain ⟨a,ha⟩ := T.atomicity A
  obtain ⟨b,hb⟩ := T.atomicity B
  obtain ⟨p,hp⟩ := T.pairTotality ha.1 hb.1
  have reduce (p : D) :
      (∃ x y, M.part x A ∧ M.part y B ∧ M.pair x y p) ↔
        ∃ x y, M.toLanguageStructure.AtomicPart x A ∧
          M.toLanguageStructure.AtomicPart y B ∧ M.pair x y p := by
    constructor
    · rintro ⟨x,y,hx,hy,hxy⟩
      exact ⟨x,y,⟨(T.pairAtomicity hxy).1,hx⟩,⟨(T.pairAtomicity hxy).2.1,hy⟩,hxy⟩
    · rintro ⟨x,y,hx,hy,hxy⟩
      exact ⟨x,y,hx.2,hy.2,hxy⟩
  apply T.support_exists_unique (fun q ⟨x,y,_,_,hxy⟩ => (T.pairAtomicity hxy).2.2)
    reduce ⟨p,a,b,ha,hb,hp⟩
  refine ⟨.ex 3 (.ex 4 (.conj (.part 3 1) (.conj (.part 4 2) (.pair 3 4 0)))),
    fun i => if i = 1 then A else B, ?_⟩
  intro q
  simp [Formula.realize,assign]

theorem edge_domain (R : D) (h : ∃ a b, M.Edge R a b) : ∃! A, M.EdgeDomain R A := by
  obtain ⟨a,b,hab⟩ := h
  have reduce (a : D) : (∃ b p, M.pair a b p ∧ M.part p R) ↔ ∃ b, M.Edge R a b := by
    constructor
    · rintro ⟨b,p,hp,hR⟩
      exact ⟨b,p,hp,⟨(T.pairAtomicity hp).2.2,hR⟩⟩
    · rintro ⟨b,p,hp,hR⟩
      exact ⟨b,p,hp,hR.2⟩
  apply T.support_exists_unique (fun a ⟨b,p,hp,_⟩ => (T.pairAtomicity hp).1)
    reduce ⟨a,b,hab⟩
  refine ⟨.ex 2 (.ex 3 (.conj (.pair 0 2 3) (.part 3 1))),fun _ => R,?_⟩
  intro a
  simp [Formula.realize,assign]

theorem member_support_union (A : D) (h : ∃ X, M.toLanguageStructure.Member X A) :
    ∃! R, M.MemberSupportUnion A R := by
  obtain ⟨X,hX⟩ := h
  obtain ⟨a,ha⟩ := T.atomicity X
  apply T.original_support (fun _ ⟨_,_,hp⟩ => hp.1) ⟨a,X,hX,ha⟩
  first_order

theorem edge_converse (R : D) (h : ∃ a b, M.Edge R a b) : ∃! S, M.EdgeConverse R S := by
  obtain ⟨a,b,hab⟩ := h
  obtain ⟨q,hq,hqR⟩ := hab
  obtain ⟨p,hp⟩ := T.pairTotality (T.pairAtomicity hq).2.1 (T.pairAtomicity hq).1
  have reduce (p : D) :
      (∃ x y q, (M.pair x y q ∧ M.part q R) ∧ M.pair y x p) ↔
        ∃ x y, M.Edge R x y ∧ M.pair y x p := by
    constructor
    · rintro ⟨x,y,q,⟨hq,hr⟩,hp⟩
      exact ⟨x,y,⟨q,hq,⟨(T.pairAtomicity hq).2.2,hr⟩⟩,hp⟩
    · rintro ⟨x,y,⟨q,hq,hr⟩,hp⟩
      exact ⟨x,y,q,⟨hq,hr.2⟩,hp⟩
  apply T.support_exists_unique (fun _ ⟨_,_,_,hp⟩ => (T.pairAtomicity hp).2.2)
    reduce ⟨p,a,b,⟨q,hq,hqR⟩,hp⟩
  refine ⟨.ex 2 (.ex 3 (.ex 4 (.conj (.conj (.pair 2 3 4) (.part 4 1)) (.pair 3 2 0)))),
    fun _ => R,?_⟩
  intro p
  simp [Formula.realize,assign]

theorem edge_composition (R S : D) (h : ∃ a b c, M.Edge R a b ∧ M.Edge S b c) :
    ∃! U, M.EdgeComposition R S U := by
  obtain ⟨a,b,c,hab,hbc⟩ := h
  obtain ⟨q,hq,hqR⟩ := hab
  obtain ⟨r,hr,hrS⟩ := hbc
  obtain ⟨p,hp⟩ := T.pairTotality (T.pairAtomicity hq).1 (T.pairAtomicity hr).2.1
  have reduce (p : D) :
      (∃ x y z q r, (M.pair x y q ∧ M.part q R) ∧ (M.pair y z r ∧ M.part r S) ∧
        M.pair x z p) ↔ ∃ x y z, M.Edge R x y ∧ M.Edge S y z ∧ M.pair x z p := by
    constructor
    · rintro ⟨x,y,z,q,r,⟨hq,hR⟩,⟨hr,hS⟩,hp⟩
      exact ⟨x,y,z,⟨q,hq,⟨(T.pairAtomicity hq).2.2,hR⟩⟩,
        ⟨r,hr,⟨(T.pairAtomicity hr).2.2,hS⟩⟩,hp⟩
    · rintro ⟨x,y,z,⟨q,hq,hR⟩,⟨r,hr,hS⟩,hp⟩
      exact ⟨x,y,z,q,r,⟨hq,hR.2⟩,⟨hr,hS.2⟩,hp⟩
  apply T.support_exists_unique (fun _ ⟨_,_,_,_,_,hp⟩ => (T.pairAtomicity hp).2.2)
    reduce ⟨p,a,b,c,⟨q,hq,hqR⟩,⟨r,hr,hrS⟩,hp⟩
  refine ⟨.ex 3 (.ex 4 (.ex 5 (.ex 6 (.ex 7
    (.conj (.conj (.pair 3 4 6) (.part 6 1))
      (.conj (.conj (.pair 4 5 7) (.part 7 2)) (.pair 3 5 0))))))),
    fun i => if i = 1 then R else S,?_⟩
  intro p
  simp [Formula.realize,assign]

end BaseTheory
namespace Structure

/-- The aggregate consisting of the least pair-closed extension of the stage base. -/
def LeastStageClosure (t R : D) : Prop :=
  M.StageClosed t R ∧ ∀ Z, M.StageClosed t Z → M.part R Z

end Structure

namespace BaseTheory

variable {M} (T : BaseTheory M)
include T

theorem leastStageClosure_iff {t R : D} :
    M.LeastStageClosure t R ↔ M.HasSupport R (M.StageAtom t) := by
  have partOf {A B : D} (h : ∀ a, M.toLanguageStructure.AtomicPart a A →
      M.toLanguageStructure.AtomicPart a B) : M.part A B := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨X,hXA,hd⟩ := T.supplementation hn
    obtain ⟨a,ha,hap⟩ := T.atomicity X
    exact hd ⟨a,hap,(h a ⟨ha,T.partTrans hap hXA⟩).2⟩
  constructor
  · intro h a
    exact ⟨fun ha => ⟨ha.1,fun Z hZ => ⟨ha.1,T.partTrans ha.2 (h.2 Z hZ)⟩⟩,
      fun ha => ha.2 R h.1⟩
  · intro h
    refine ⟨⟨fun a ha => (h a).mpr (T.stage_contains_base ha), ?_⟩,
      fun Z hZ => partOf fun a ha => ((h a).mp ha).2 Z hZ⟩
    intro a b c ha hb hp
    exact (h c).mpr (T.stage_closed_under_pair ((h a).mp ha) ((h b).mp hb) hp)

theorem leastStageClosure_unique {t R S : D}
    (hR : M.LeastStageClosure t R) (hS : M.LeastStageClosure t S) : R = S :=
  T.partAntisymm (hR.2 S hS.1) (hS.2 R hR.1)

end BaseTheory
end Mereology.Paired

namespace Mereology.AmbientProfileTrees

open OrdinalStages Paired
open AmbientTreeAggregates (covers singleton singleton_covers singleton_atomicPart)
open AmbientFiniteTrees (Tree setMemSpec setMemSpec_correct)

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "K" => model T E H A
local notation "P" => leaves T E H A
local notation "mark" => marker T E H A

/-- At every positive cutoff the tree model represents the least closure,
using the set of base leaves and its tree closure. -/
theorem leastStageClosure_exists (B : CodedStages H) (i : N.Ordinal)
    (hi : T.ordinalFrame.lt T.ordinalFrame.zero i) :
    ∃! R, (K).LeastStageClosure (mark i) R := by
  let C := treeBase T E H A B
  obtain ⟨base,hbase⟩ := base_set T E H A B i
  have hz := (hbase _).mpr (Or.inl ⟨T.ordinalFrame.zero,hi,rfl⟩)
  have ht (x : U) (hx : N.mem x base) : Tree T P x := by
    apply AmbientFiniteTrees.tree_base T
    rcases (hbase x).mp hx with ⟨j,_,rfl⟩ | ⟨b,_,rfl⟩
    · exact (leaves_correct T E H A _).mpr ⟨.inl j,rfl⟩
    · exact (leaves_correct T E H A _).mpr ⟨.inr b,rfl⟩
  have hb (a : Aggregate T E H A) : (K).StageBase (mark i) a ↔
      ∃ x, ∃ hx : Tree T P x, N.mem x base ∧ a = singleton T P hx := by
    constructor
    · intro ha
      rcases (stageBase_iff T E H A).mp ha with ⟨j,hj,rfl⟩ | ⟨b,hb,rfl⟩
      · exact ⟨_,leaf_tree T E H A (.inl j),(hbase _).mpr (Or.inl ⟨j,hj,rfl⟩),
          copied_single T E H A (.inl j)⟩
      · exact ⟨_,leaf_tree T E H A (.inr b),(hbase _).mpr (Or.inr ⟨b,hb,rfl⟩),
          copied_single T E H A (.inr b)⟩
    · rintro ⟨x,hx,hm,rfl⟩
      rcases (hbase x).mp hm with ⟨j,hj,rfl⟩ | ⟨b,hb,rfl⟩
      · exact (stageBase_iff T E H A).mpr (Or.inl ⟨j,hj,(copied_single T E H A (.inl j)).symm⟩)
      · exact (stageBase_iff T E H A).mpr (Or.inr ⟨b,hb,(copied_single T E H A (.inr b)).symm⟩)
  obtain ⟨bound,htree,hStage⟩ := AmbientTreeAggregates.stage_support_set (labels T E H A) hb ⟨_,hz⟩ ht
  obtain ⟨D,hD⟩ := ClassTemplate.comprehension T (setMemSpec bound)
  have hmem (x : U) : N.inClass x D ↔ N.mem x bound := (hD x).trans (setMemSpec_correct bound x)
  obtain ⟨x,hx⟩ := (show ∃ x, N.mem x base from ⟨_,hz⟩)
  have Hbase := (hb _).mpr ⟨x,ht x hx,hx,rfl⟩
  have hSingleton := Paired.BaseTheory.stage_of_atom (C.stage_contains_base Hbase)
  let R : Aggregate T E H A :=
    ⟨D,⟨x,(hmem x).mpr ((hStage _).mp hSingleton x
      ((singleton_covers T P _ x).mpr rfl))⟩,fun y hy => htree y ((hmem y).mp hy)⟩
  have hR : (K).LeastStageClosure (mark i) R := (C.leastStageClosure_iff).mpr (by
    intro a
    constructor
    · intro ha
      obtain ⟨y,hy,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) ha.1
      have hr := (hmem y).mp ((singleton_atomicPart (labels T E H A) hy).mp ha)
      have hs : (K).Stage (mark i) (singleton T P hy) := (hStage _).mpr fun q hq =>
        ((singleton_covers T P hy q).mp hq).symm ▸ hr
      exact hs _ ⟨ha.1,C.partRefl _⟩
    · intro ha
      obtain ⟨y,hy,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) ha.1
      exact (singleton_atomicPart (labels T E H A) hy).mpr
        ((hmem y).mpr ((hStage _).mp (Paired.BaseTheory.stage_of_atom ha) y
          ((singleton_covers T P hy y).mpr rfl))))
  exact ⟨R,hR,fun U hU => C.leastStageClosure_unique hU hR⟩

end Mereology.AmbientProfileTrees
