import Mereology.AmbientTreeStageCodes
import Mereology.RepresentedProfiles

namespace Mereology.AmbientProfileTrees

open OrdinalStages
open ClassTemplate (val1 val2 val3)

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1

noncomputable def leaves : ClassTemplate N [.set] :=
  (((RepresentedProfiles.isToken T E H A).at1 v0).conj
    ((AmbientFiniteTrees.leafGraph T).at2 v0 v1)).ex .set

theorem leaves_correct (p : U) :
    (leaves T E H A).holds (val1 N p) ↔
      ∃ a : RepresentedProfiles.Token T E H, p = AmbientFiniteTrees.leaf T
        (RepresentedProfiles.tokenCode T E H a) := by
  simp only [leaves, ClassTemplate.holds_ex, ClassTemplate.holds_conj, ClassTemplate.holds_at1,
    ClassTemplate.holds_at2, val1, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨x,hx,hp⟩
    obtain ⟨a,rfl⟩ := (RepresentedProfiles.isToken_correct T E H A x).mp hx
    exact ⟨a,(AmbientFiniteTrees.leafGraph_correct T _ p).mp hp⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,(RepresentedProfiles.isToken_correct T E H A _).mpr ⟨a,rfl⟩,
      (AmbientFiniteTrees.leafGraph_correct T _ _).mpr rfl⟩

theorem leaf_tree (a : RepresentedProfiles.Token T E H) :
    AmbientFiniteTrees.Tree T (leaves T E H A)
      (AmbientFiniteTrees.leaf T (RepresentedProfiles.tokenCode T E H a)) :=
  AmbientFiniteTrees.tree_base T ((leaves_correct T E H A _).mpr ⟨a,rfl⟩)

abbrev Aggregate := AmbientTreeAggregates.Aggregate T (leaves T E H A)

noncomputable def markerCoding : AmbientTreeAggregates.CodingMarkers T (leaves T E H A) where
  marker i := AmbientFiniteTrees.leaf T (RepresentedProfiles.tokenCode T E H (.inl i))
  injective := fun {_ _} e => Sum.inl.inj (RepresentedProfiles.tokenCode_injective T E H
    (AmbientFiniteTrees.leaf_injective T e))
  tree i := leaf_tree T E H A (.inl i)
  graph := (((RepresentedProfiles.markerToken T E).at2 v1 v0).conj
    ((AmbientFiniteTrees.leafGraph T).at2 v0 v2)).ex .set
  graph_correct := by
    intro i p
    simp only [ClassTemplate.holds_ex, ClassTemplate.holds_conj, ClassTemplate.holds_at2,
      val2, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
    constructor
    · rintro ⟨x,hx,hp⟩
      obtain ⟨j,hj,rfl⟩ := (RepresentedProfiles.markerToken_correct T E H i.val x).mp hx
      have e : i = j := Subtype.ext hj
      exact e.symm ▸ (AmbientFiniteTrees.leafGraph_correct T _ p).mp hp
    · rintro rfl
      exact ⟨_,(RepresentedProfiles.markerToken_correct T E H i.val _).mpr ⟨i,rfl,rfl⟩,
        (AmbientFiniteTrees.leafGraph_correct T _ _).mpr rfl⟩

private theorem copy_exists (X : RepresentedProfiles.Aggregate T E H) :
    ∃ B : Aggregate T E H A, ∀ p, AmbientTreeAggregates.covers T (leaves T E H A) B p ↔
      ∃ x, N.inClass x X.val ∧ p = AmbientFiniteTrees.leaf T x := by
  let memIn : ClassTemplate N [.set,.class] := .atom (.classMem v0 v1)
  let body : ClassTemplate N [.set,.class,.set] :=
    (memIn.at2 v0 v1).conj ((AmbientFiniteTrees.leafGraph T).at2 v0 v2)
  let F := (body.ex .set).fix (s := .class) X.val
  have hF (p : U) : F.holds (val1 N p) ↔
      ∃ x, N.inClass x X.val ∧ p = AmbientFiniteTrees.leaf T x := by
    simp only [F, body, memIn, ClassTemplate.holds_fix, ClassTemplate.holds_ex,
      ClassTemplate.holds_conj, ClassTemplate.holds_at2, ClassTemplate.holds_atom,
      ClassFormula.holds, val1, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
    exact exists_congr fun x => and_congr Iff.rfl (AmbientFiniteTrees.leafGraph_correct T x p)
  obtain ⟨a,ha⟩ := X.property.1
  obtain ⟨B,hB⟩ := AmbientTreeAggregates.represent T (leaves T E H A) F
    ⟨_,(hF _).mpr ⟨_,ha,rfl⟩⟩ (by
      intro p hp
      obtain ⟨x,hx,rfl⟩ := (hF p).mp hp
      obtain ⟨a,rfl⟩ := X.property.2 x hx
      exact leaf_tree T E H A a)
  exact ⟨B,fun p => (hB p).trans (hF p)⟩

noncomputable def copy (X : RepresentedProfiles.Aggregate T E H) : Aggregate T E H A :=
  (copy_exists T E H A X).choose

theorem copy_spec (X : RepresentedProfiles.Aggregate T E H) (p : U) :
    AmbientTreeAggregates.covers T (leaves T E H A) (copy T E H A X) p ↔
      ∃ x, N.inClass x X.val ∧ p = AmbientFiniteTrees.leaf T x :=
  (copy_exists T E H A X).choose_spec p

theorem copy_leaf (X : RepresentedProfiles.Aggregate T E H) (x : U) :
    AmbientTreeAggregates.covers T (leaves T E H A) (copy T E H A X)
      (AmbientFiniteTrees.leaf T x) ↔ N.inClass x X.val := by
  exact (copy_spec T E H A X _).trans
    ⟨fun ⟨y,hy,h⟩ => (AmbientFiniteTrees.leaf_injective T h).symm ▸ hy,
     fun h => ⟨x,h,rfl⟩⟩

theorem copy_injective : Function.Injective (copy T E H A) := by
  intro X Y e
  apply Subtype.ext
  apply T.classExtensionality
  intro x
  rw [← copy_leaf T E H A X x, ← copy_leaf T E H A Y x, e]

def labels (a X : Aggregate T E H A) : Prop :=
  ∃ b Y, (RepresentedProfiles.aggregates T E H A).structureOf.labels b Y ∧
    a = copy T E H A b ∧ X = copy T E H A Y

noncomputable def model : Paired.Structure (Aggregate T E H A) :=
  AmbientTreeAggregates.model T (leaves T E H A) (labels T E H A)

theorem copied_label {a X : RepresentedProfiles.Aggregate T E H} :
    (model T E H A).labels (copy T E H A a) (copy T E H A X) ↔
      (RepresentedProfiles.aggregates T E H A).structureOf.labels a X := by
  constructor
  · rintro ⟨b,Y,hb,eb,eY⟩
    obtain rfl := copy_injective T E H A eb
    obtain rfl := copy_injective T E H A eY
    exact hb
  · intro h
    exact ⟨a,X,h,rfl,rfl⟩

theorem copied_part {X Y : RepresentedProfiles.Aggregate T E H} :
    (model T E H A).part (copy T E H A X) (copy T E H A Y) ↔
      (RepresentedProfiles.aggregates T E H A).structureOf.part X Y := by
  constructor
  · intro h a ha
    exact (copy_leaf T E H A Y _).mp (h _ ((copy_leaf T E H A X _).mpr ha))
  · intro h p hp
    obtain ⟨x,hx,rfl⟩ := (copy_spec T E H A X p).mp hp
    obtain ⟨a,rfl⟩ := X.property.2 x hx
    exact (copy_leaf T E H A Y _).mpr (h a hx)

theorem copied_single (a : RepresentedProfiles.Token T E H) :
    copy T E H A ((RepresentedProfiles.aggregates T E H A).single a) =
      AmbientTreeAggregates.singleton T (leaves T E H A) (leaf_tree T E H A a) := by
  apply AmbientTreeAggregates.ext T (leaves T E H A)
  intro p
  rw [copy_spec, AmbientTreeAggregates.singleton_covers]
  exact ⟨fun ⟨x,hx,hp⟩ => hp.trans (congrArg (AmbientFiniteTrees.leaf T)
      ((RepresentedProfiles.single_spec T E H a x).mp hx)),
    fun h => ⟨_,(RepresentedProfiles.single_spec T E H a _).mpr rfl,h⟩⟩

local notation "img" => copy T E H A

theorem copied_atom {a : RepresentedProfiles.Aggregate T E H} :
    (model T E H A).toLanguageStructure.Atom (img a) ↔ (RepresentedProfiles.aggregates T E H A).structureOf.Atom a := by
  constructor
  · intro ha b hb
    exact copy_injective T E H A (ha _ ((copied_part T E H A).mpr hb))
  · intro ha
    obtain ⟨i,rfl⟩ := (RepresentedProfiles.aggregates T E H A).atoms_iff.mp ha
    rw [copied_single]
    exact AmbientTreeAggregates.singleton_atom (labels T E H A) (leaf_tree T E H A i)

theorem copied_atomicPart {a X : RepresentedProfiles.Aggregate T E H} :
    (model T E H A).toLanguageStructure.AtomicPart (img a) (img X) ↔ (RepresentedProfiles.aggregates T E H A).structureOf.AtomicPart a X :=
  and_congr (copied_atom T E H A) (copied_part T E H A)

theorem copied_part_atom_is_copy {X : RepresentedProfiles.Aggregate T E H}
    {a : Aggregate T E H A} (ha : (model T E H A).toLanguageStructure.AtomicPart a (img X)) :
    ∃ b, (RepresentedProfiles.aggregates T E H A).structureOf.AtomicPart b X ∧ a = img b := by
  obtain ⟨p,hp,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) ha.1
  have hpX := (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) hp).mp ha
  obtain ⟨x,hx,rfl⟩ := (copy_spec T E H A X p).mp hpX
  obtain ⟨b,rfl⟩ := X.property.2 x hx
  have he := copied_single T E H A b
  exact ⟨_,(copied_atomicPart T E H A).mp (he.symm ▸ ha),he.symm⟩

theorem copied_labeled {X : RepresentedProfiles.Aggregate T E H} :
    (model T E H A).toLanguageStructure.Labeled (img X) ↔ (RepresentedProfiles.aggregates T E H A).structureOf.Labeled X := by
  constructor
  · rintro ⟨a,b,Y,hb,_,he⟩
    exact ⟨b,(copy_injective T E H A he).symm ▸ hb⟩
  · rintro ⟨a,ha⟩
    exact ⟨_,(copied_label T E H A).mpr ha⟩

theorem copied_empty {a : RepresentedProfiles.Aggregate T E H} :
    (model T E H A).toLanguageStructure.Empty (img a) ↔ (RepresentedProfiles.aggregates T E H A).structureOf.Empty a := by
  refine and_congr (copied_atom T E H A) ⟨?_,?_⟩
  · rintro h ⟨X,hX⟩
    exact h ⟨_,(copied_label T E H A).mpr hX⟩
  · rintro h ⟨X,b,Y,hb,he,_⟩
    exact h ⟨Y,(copy_injective T E H A he).symm ▸ hb⟩

theorem copied_member {X Y : RepresentedProfiles.Aggregate T E H} :
    (model T E H A).toLanguageStructure.Member (img X) (img Y) ↔ (RepresentedProfiles.aggregates T E H A).structureOf.Member X Y := by
  constructor
  · rintro ⟨a,⟨b,Z,hb,rfl,he⟩,ha⟩
    exact ⟨b,(copy_injective T E H A he).symm ▸ hb,(copied_part T E H A).mp ha⟩
  · rintro ⟨a,ha,hp⟩
    exact ⟨_,(copied_label T E H A).mpr ha,(copied_part T E H A).mpr hp⟩

theorem copied_type {X e : RepresentedProfiles.Aggregate T E H} :
    (model T E H A).toLanguageStructure.HasType (img X) (img e) ↔ (RepresentedProfiles.aggregates T E H A).structureOf.HasType X e :=
  and_congr (copied_labeled T E H A) (and_congr (copied_empty T E H A) (copied_part T E H A))

theorem hasType_iff {X e : Aggregate T E H A} :
    (model T E H A).toLanguageStructure.HasType X e ↔ ∃ Y i, (RepresentedProfiles.aggregates T E H A).structureOf.HasType Y i ∧ X = img Y ∧ e = img i := by
  constructor
  · rintro ⟨⟨a,b,Y,hb,_,rfl⟩,he,hpart⟩
    obtain ⟨i,_,rfl⟩ := copied_part_atom_is_copy T E H A ⟨he.1,hpart⟩
    exact ⟨Y,i,(copied_type T E H A).mp
      ⟨⟨_,(copied_label T E H A).mpr hb⟩,he,hpart⟩,rfl,rfl⟩
  · rintro ⟨Y,i,h,rfl,rfl⟩
    exact (copied_type T E H A).mpr h

theorem step_iff {a b : Aggregate T E H A} :
    (model T E H A).toLanguageStructure.Step a b ↔ ∃ i j, (RepresentedProfiles.aggregates T E H A).structureOf.Step i j ∧ a = img i ∧ b = img j := by
  constructor
  · rintro ⟨X,Y,hX,hY,hXY⟩
    obtain ⟨X,i,hXold,rfl,rfl⟩ := (hasType_iff T E H A).mp hX
    obtain ⟨Y,j,hYold,rfl,rfl⟩ := (hasType_iff T E H A).mp hY
    exact ⟨i,j,⟨X,Y,hXold,hYold,(copied_member T E H A).mp hXY⟩,rfl,rfl⟩
  · rintro ⟨i,j,⟨X,Y,hX,hY,hXY⟩,rfl,rfl⟩
    exact ⟨_,_,(copied_type T E H A).mpr hX,(copied_type T E H A).mpr hY,
      (copied_member T E H A).mpr hXY⟩

theorem copied_down {X : RepresentedProfiles.Aggregate T E H} (hX : (RepresentedProfiles.aggregates T E H A).structureOf.Down X) :
    (model T E H A).toLanguageStructure.Down (img X) := by
  constructor
  · intro p hp
    obtain ⟨a,ha,rfl⟩ := copied_part_atom_is_copy T E H A hp
    exact (copied_empty T E H A).mpr (hX.1 a ha)
  · intro p q hp hq
    obtain ⟨i,j,hij,ei,rfl⟩ := (step_iff T E H A).mp hq
    exact ei.symm ▸ (copied_atomicPart T E H A).mpr
      (hX.2 j i ((copied_atomicPart T E H A).mp hp) hij)

private theorem old_trace (Z : Aggregate T E H A)
    (hne : ∃ a : RepresentedProfiles.Token T E H,
      AmbientTreeAggregates.covers T (leaves T E H A) Z
        (AmbientFiniteTrees.leaf T (RepresentedProfiles.tokenCode T E H a))) :
    ∃ Y : RepresentedProfiles.Aggregate T E H, ∀ x, N.inClass x Y.val ↔
      (∃ a : RepresentedProfiles.Token T E H, RepresentedProfiles.tokenCode T E H a = x) ∧
      AmbientTreeAggregates.covers T (leaves T E H A) Z (AmbientFiniteTrees.leaf T x) := by
  let elem : ClassTemplate N [.class,.set] := .atom (.classMem v1 v0)
  let body : ClassTemplate N [.set,.class,.set] :=
    ((AmbientFiniteTrees.leafGraph T).at2 v2 v0).conj (elem.at2 v1 v0)
  let F := (RepresentedProfiles.isToken T E H A).conj ((body.ex .set).fix (s := .class) Z.val)
  obtain ⟨C,hC⟩ := ClassTemplate.comprehension T F
  have spec (x : U) : N.inClass x C ↔
      (∃ a : RepresentedProfiles.Token T E H, RepresentedProfiles.tokenCode T E H a = x) ∧
      AmbientTreeAggregates.covers T (leaves T E H A) Z (AmbientFiniteTrees.leaf T x) := by
    rw [hC]
    simp only [F, body, elem, ClassTemplate.holds_conj, ClassTemplate.holds_ex, ClassTemplate.holds_fix,
      ClassTemplate.holds_at2, ClassTemplate.holds_atom, ClassFormula.holds,
      TwoSortedModel.Valuation.push, TwoSortedModel.domain]
    exact and_congr (RepresentedProfiles.isToken_correct T E H A x)
      ⟨fun ⟨p,hp,hm⟩ => (AmbientFiniteTrees.leafGraph_correct T x p).mp hp ▸ hm,
       fun hm => ⟨_,(AmbientFiniteTrees.leafGraph_correct T x _).mpr rfl,hm⟩⟩
  exact ⟨⟨C,hne.imp (fun a ha => (spec _).mpr ⟨⟨a,rfl⟩,ha⟩),
      fun x hx => ((spec x).mp hx).1⟩,spec⟩

theorem atomic_projection (Z : Aggregate T E H A)
    {e : RepresentedProfiles.Aggregate T E H}
    (he : (model T E H A).toLanguageStructure.AtomicPart (img e) Z) :
    ∃ Y : RepresentedProfiles.Aggregate T E H,
      ∀ a, (RepresentedProfiles.aggregates T E H A).structureOf.AtomicPart a Y ↔ (model T E H A).toLanguageStructure.AtomicPart (img a) Z := by
  obtain ⟨b,rfl⟩ := (RepresentedProfiles.aggregates T E H A).atoms_iff.mp
    ((copied_atom T E H A).mp he.1)
  have hne := (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) (leaf_tree T E H A b)).mp
    (copied_single T E H A b ▸ he)
  obtain ⟨Y,hY⟩ := old_trace T E H A Z ⟨b,hne⟩
  have heq (a : RepresentedProfiles.Aggregate T E H) :
      (RepresentedProfiles.aggregates T E H A).structureOf.AtomicPart a Y ↔ (model T E H A).toLanguageStructure.AtomicPart (img a) Z := by
    constructor <;> intro h
    · obtain ⟨j,rfl⟩ := (RepresentedProfiles.aggregates T E H A).atoms_iff.mp h.1
      rw [copied_single]
      exact (AmbientTreeAggregates.singleton_atomicPart (labels T E H A)
        (leaf_tree T E H A j)).mpr (((hY _).mp ((RepresentedProfiles.aggregates T E H A).single_part.mp h.2)).2)
    · obtain ⟨j,rfl⟩ := (RepresentedProfiles.aggregates T E H A).atoms_iff.mp
        ((copied_atom T E H A).mp h.1)
      refine ⟨(RepresentedProfiles.aggregates T E H A).atom_single j,(RepresentedProfiles.aggregates T E H A).single_part.mpr ((hY _).mpr ⟨⟨j,rfl⟩,?_⟩)⟩
      exact (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) (leaf_tree T E H A j)).mp
        (copied_single T E H A j ▸ h)
  exact ⟨Y,heq⟩

private theorem down_projection (Z : Aggregate T E H A)
    (hZ : (model T E H A).toLanguageStructure.Down Z) {e : RepresentedProfiles.Aggregate T E H}
    (he : (model T E H A).toLanguageStructure.AtomicPart (img e) Z) :
    ∃ Y, (RepresentedProfiles.aggregates T E H A).structureOf.Down Y ∧
      ∀ a, (RepresentedProfiles.aggregates T E H A).structureOf.AtomicPart a Y ↔
        (model T E H A).toLanguageStructure.AtomicPart (img a) Z := by
  obtain ⟨Y,heq⟩ := atomic_projection T E H A Z he
  exact ⟨Y,⟨fun a ha => (copied_empty T E H A).mp (hZ.1 _ ((heq a).mp ha)),
    fun a b ha hb => (heq b).mpr (hZ.2 _ _ ((heq a).mp ha)
      ((step_iff T E H A).mpr ⟨b,a,hb,rfl,rfl⟩))⟩,heq⟩

theorem copied_below {a b : RepresentedProfiles.Aggregate T E H} :
    (model T E H A).toLanguageStructure.Below (img a) (img b) ↔ (RepresentedProfiles.aggregates T E H A).structureOf.Below a b := by
  constructor
  · rintro ⟨⟨ha,hb,hreach⟩,hne⟩
    refine ⟨⟨(copied_empty T E H A).mp ha,(copied_empty T E H A).mp hb,?_⟩,
      fun e => hne (congrArg img e)⟩
    intro X hX h
    exact (copied_atomicPart T E H A).mp
      (hreach _ (copied_down T E H A hX) ((copied_atomicPart T E H A).mpr h))
  · rintro ⟨⟨ha,hb,hreach⟩,hne⟩
    refine ⟨⟨(copied_empty T E H A).mpr ha,(copied_empty T E H A).mpr hb,?_⟩,
      fun e => hne (copy_injective T E H A e)⟩
    intro Z hZ h
    obtain ⟨Y,hY,heq⟩ := down_projection T E H A Z hZ h
    exact (heq a).mp (hreach Y hY ((heq b).mpr h))

noncomputable def marker (i : N.Ordinal) : Aggregate T E H A :=
  img ((RepresentedProfiles.aggregates T E H A).marker i)

theorem marker_below {i j : N.Ordinal} :
    (model T E H A).toLanguageStructure.Below (marker T E H A i) (marker T E H A j) ↔ T.ordinalFrame.lt i j :=
  (copied_below T E H A).trans (RepresentedProfiles.aggregates T E H A).below_iff

theorem type_iff_marker {a : Aggregate T E H A} :
    (model T E H A).IsType a ↔ ∃ i, a = marker T E H A i := by
  constructor
  · rintro ⟨he,X,hX,hpart⟩
    obtain ⟨Y,b,hb,_,rfl⟩ := (hasType_iff T E H A).mp ⟨hX,he,hpart⟩
    obtain ⟨i,rfl⟩ := (RepresentedProfiles.aggregates T E H A).empty_iff.mp hb.2.1
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    let X := (RepresentedProfiles.aggregates T E H A).contents (emptyLabel H i)
    have hx : (RepresentedProfiles.aggregates T E H A).structureOf.HasType X ((RepresentedProfiles.aggregates T E H A).marker i) :=
      (RepresentedProfiles.aggregates T E H A).typed_iff.mpr ⟨emptyLabel H i,rfl,rfl⟩
    have h := (copied_type T E H A).mpr hx
    exact ⟨h.2.1,_,h.1,h.2.2⟩

/-- Every stage whose base is represented by a nonempty ambient set of
leaves has internal stage codes in this single finite-tree model. -/
theorem stage_support_and_codes_of_base (G : ReverseGlobalChoice.Enumeration (N := N))
    {t : Aggregate T E H A} {base : U}
    (hb : ∃ x, N.mem x base)
    (hLeaves : ∀ x, N.mem x base → (leaves T E H A).holds (val1 N x))
    (hBase : ∀ a, (model T E H A).StageBase t a ↔
      ∃ x, ∃ hx : AmbientFiniteTrees.Tree T (leaves T E H A) x,
        N.mem x base ∧ a = AmbientTreeAggregates.singleton T (leaves T E H A) hx) :
    ∃ bound, (∀ X, (model T E H A).Stage t X ↔
      ∀ x, AmbientTreeAggregates.covers T (leaves T E H A) X x → N.mem x bound) ∧
      ∃ I B, (model T E H A).StageCodes t I B := by
  have tree (x : U) (hx : N.mem x base) : AmbientFiniteTrees.Tree T (leaves T E H A) x :=
    AmbientFiniteTrees.tree_base T (hLeaves x hx)
  obtain ⟨U,hU,hStage⟩ := AmbientTreeAggregates.stage_support_set (labels T E H A) hBase hb tree
  obtain ⟨x,hx⟩ := hb
  let X := AmbientTreeAggregates.singleton T (leaves T E H A) (tree x hx)
  have hX : (model T E H A).Stage t X := by
    intro a ha
    have ea := (AmbientTreeAggregates.singleton_atom (labels T E H A) (tree x hx)) a ha.2
    subst a
    exact (AmbientTreeAggregates.stageAtom_iff_tree (labels T E H A) hBase ⟨x,hx⟩ tree (tree x hx)).mpr
      (AmbientFiniteTrees.tree_base T ((AmbientFiniteTrees.setMemSpec_correct base x).mpr hx))
  refine ⟨U,hStage,AmbientTreeAggregates.stage_codes_from_support (markerCoding T E H A) G (labels T E H A)
    ⟨x,(hStage X).mp hX x ((AmbientTreeAggregates.singleton_covers T (leaves T E H A) _ x).mpr rfl)⟩
    hU hStage⟩

private noncomputable def labelLeafSpec : ClassTemplate N [.set,.set] :=
  (((RepresentedProfiles.labelToken T E H A).at2 v1 v0).conj
    ((AmbientFiniteTrees.leafGraph T).at2 v0 v2)).ex .set

private theorem labelLeafSpec_correct (x p : U) :
    (labelLeafSpec T E H A).holds (val2 N x p) ↔
      ∃ a : Label H, x = E.encode a.val ∧
        p = AmbientFiniteTrees.leaf T (RepresentedProfiles.tokenCode T E H (.inr a)) := by
  simp only [labelLeafSpec, ClassTemplate.holds_ex, ClassTemplate.holds_conj, ClassTemplate.holds_at2,
    val2, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨q,hq,hp⟩
    obtain ⟨a,ha,rfl⟩ := (RepresentedProfiles.labelToken_correct T E H A x q).mp hq
    exact ⟨a,ha,(AmbientFiniteTrees.leafGraph_correct T _ p).mp hp⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,(RepresentedProfiles.labelToken_correct T E H A x _).mpr ⟨a,ha,rfl⟩,
      (AmbientFiniteTrees.leafGraph_correct T _ _).mpr rfl⟩

private noncomputable def markerLeafSpec : ClassTemplate N [.set,.set] :=
  ((ClassTemplate.atom (.ordinalSpec v0)).conj
    ((markerCoding T E H A).graph.at2 v0 v1))

private theorem markerLeafSpec_correct (x p : U) :
    (markerLeafSpec T E H A).holds (val2 N x p) ↔
      ∃ i : N.Ordinal, x = i.val ∧
        p = AmbientFiniteTrees.leaf T (RepresentedProfiles.tokenCode T E H (.inl i)) := by
  simp only [markerLeafSpec, ClassTemplate.holds_conj, ClassTemplate.holds_atom,
    ClassFormula.holds_ordinalSpec, ClassTemplate.holds_at2, val2, TwoSortedModel.Valuation.push]
  constructor
  · rintro ⟨hx,hp⟩
    exact ⟨⟨x,hx⟩,rfl,((markerCoding T E H A).graph_correct ⟨x,hx⟩ p).mp hp⟩
  · rintro ⟨i,rfl,hp⟩
    exact ⟨i.property,((markerCoding T E H A).graph_correct i p).mpr hp⟩

include T in
private theorem image (B : U) (F : ClassTemplate N [.set,.set])
    (total : ∀ x, N.mem x B → ∃! p, F.holds (val2 N x p)) :
    ∃ C, ∀ p, N.mem p C ↔ ∃ x, N.mem x B ∧ F.holds (val2 N x p) :=
  T.image_definable B _ F.binarySet total

include A in
/-- The base at a cutoff consists of the images of the earlier ordinal
markers and the earlier admitted label codes. Both sources are ambient
sets, so Replacement constructs their leaf images. -/
theorem base_set (B : CodedStages H) (i : N.Ordinal) :
    ∃ base, ∀ p, N.mem p base ↔
      (∃ j : N.Ordinal, T.ordinalFrame.lt j i ∧
        p = AmbientFiniteTrees.leaf T (RepresentedProfiles.tokenCode T E H (.inl j))) ∨
      ∃ a : Label H, T.ordinalFrame.lt a.val.1 i ∧
        p = AmbientFiniteTrees.leaf T (RepresentedProfiles.tokenCode T E H (.inr a)) := by
  let F := markerLeafSpec T E H A
  let G := labelLeafSpec T E H A
  obtain ⟨C,hC⟩ := image T i.val F (by
    intro x hx
    let j : N.Ordinal := ⟨x,T.ordinal_member i.property hx⟩
    refine ⟨_,(markerLeafSpec_correct T E H A x _).mpr ⟨j,rfl,rfl⟩,fun p hp => ?_⟩
    obtain ⟨k,hk,e⟩ := (markerLeafSpec_correct T E H A x p).mp hp
    exact (show j = k from Subtype.ext hk).symm ▸ e)
  obtain ⟨D,hD⟩ := image T (B.earlier i) G (by
    intro x hx
    obtain ⟨q,rfl⟩ := E.surjective x
    have hq := (B.mem_earlier i q).mp hx
    let a : Label H := ⟨q,hq.2⟩
    refine ⟨_,(labelLeafSpec_correct T E H A _ _).mpr ⟨a,rfl,rfl⟩,fun p hp => ?_⟩
    obtain ⟨b,hb,e⟩ := (labelLeafSpec_correct T E H A _ p).mp hp
    exact (show a = b from Subtype.ext (E.injective hb)).symm ▸ e)
  obtain ⟨Q,hQ⟩ := T.pairing C D
  obtain ⟨base,hbase⟩ := T.union Q
  refine ⟨base,fun p => (hbase p).trans ?_⟩
  have hCm : N.mem p C ↔ ∃ j : N.Ordinal, T.ordinalFrame.lt j i ∧
      p = AmbientFiniteTrees.leaf T (RepresentedProfiles.tokenCode T E H (.inl j)) := by
    refine (hC p).trans ⟨?_,?_⟩
    · rintro ⟨x,hx,hm⟩
      obtain ⟨j,rfl,rfl⟩ := (markerLeafSpec_correct T E H A x p).mp hm
      exact ⟨j,hx,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨j.val,hj,(markerLeafSpec_correct T E H A _ _).mpr ⟨j,rfl,rfl⟩⟩
  have hDm : N.mem p D ↔ ∃ a : Label H, T.ordinalFrame.lt a.val.1 i ∧
      p = AmbientFiniteTrees.leaf T (RepresentedProfiles.tokenCode T E H (.inr a)) := by
    refine (hD p).trans ⟨?_,?_⟩
    · rintro ⟨x,hx,hm⟩
      obtain ⟨a,rfl,rfl⟩ := (labelLeafSpec_correct T E H A x p).mp hm
      exact ⟨a,((B.mem_earlier i a.val).mp hx).1,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨E.encode a.val,(B.mem_earlier i a.val).mpr ⟨ha,a.property⟩,
        (labelLeafSpec_correct T E H A _ _).mpr ⟨a,rfl,rfl⟩⟩
  constructor
  · rintro ⟨x,hx,hp⟩
    rcases (hQ x).mp hx with rfl | rfl
    · exact Or.inl (hCm.mp hp)
    · exact Or.inr (hDm.mp hp)
  · rintro (hm | hm)
    · exact ⟨C,(hQ C).mpr (Or.inl rfl),hCm.mpr hm⟩
    · exact ⟨D,(hQ D).mpr (Or.inr rfl),hDm.mpr hm⟩

theorem stageBase_iff {i : N.Ordinal} {a : Aggregate T E H A} :
    (model T E H A).StageBase (marker T E H A i) a ↔
      (∃ j : N.Ordinal, T.ordinalFrame.lt j i ∧ a = marker T E H A j) ∨
      ∃ b : Label H, T.ordinalFrame.lt b.val.1 i ∧
        a = copy T E H A ((RepresentedProfiles.aggregates T E H A).single (.inr b)) := by
  constructor
  · rintro (⟨ht,hlt⟩ | ⟨X,e,hl,he,hlt⟩)
    · obtain ⟨j,rfl⟩ := (type_iff_marker T E H A).mp ht
      exact Or.inl ⟨j,(marker_below T E H A).mp hlt,rfl⟩
    · obtain ⟨c,Y,⟨b,rfl,rfl⟩,rfl,rfl⟩ := hl
      obtain ⟨j,rfl⟩ := (type_iff_marker T E H A).mp ⟨he.2.1,_,he.1,he.2.2⟩
      have hOld := (copied_type T E H A).mp he
      obtain ⟨c,hc,hGrade⟩ := (RepresentedProfiles.aggregates T E H A).typed_iff.mp hOld
      have ee := (RepresentedProfiles.aggregates T E H A).contents_injective hc
      subst c
      change b.val.1 = j at hGrade
      exact Or.inr ⟨b,hGrade.symm ▸ (marker_below T E H A).mp hlt,rfl⟩
  · rintro (⟨j,hj,rfl⟩ | ⟨b,hb,rfl⟩)
    · exact Or.inl ⟨(type_iff_marker T E H A).mpr ⟨j,rfl⟩,(marker_below T E H A).mpr hj⟩
    · exact Or.inr ⟨_,marker T E H A b.val.1,
        (copied_label T E H A).mpr ⟨b,rfl,rfl⟩,
        (copied_type T E H A).mpr ((RepresentedProfiles.aggregates T E H A).typed_iff.mpr
          ⟨b,rfl,rfl⟩),(marker_below T E H A).mpr hb⟩

/-- The actual nonzero cutoff stages of the finite-tree profile model
have internal coding aggregates. -/
theorem stage_support_and_codes (B : CodedStages H) (G : ReverseGlobalChoice.Enumeration (N := N))
    (i : N.Ordinal) (hi : T.ordinalFrame.lt T.ordinalFrame.zero i) :
    ∃ bound, (∀ X, (model T E H A).Stage (marker T E H A i) X ↔
      ∀ x, AmbientTreeAggregates.covers T (leaves T E H A) X x → N.mem x bound) ∧
      ∃ I Q, (model T E H A).StageCodes (marker T E H A i) I Q := by
  obtain ⟨base,hbase⟩ := base_set T E H A B i
  apply stage_support_and_codes_of_base T E H A G (base := base)
  · exact ⟨_,(hbase _).mpr (Or.inl ⟨T.ordinalFrame.zero,hi,rfl⟩)⟩
  · intro p hp
    rcases (hbase p).mp hp with ⟨j,_,rfl⟩ | ⟨b,_,rfl⟩
    · exact (leaves_correct T E H A _).mpr ⟨.inl j,rfl⟩
    · exact (leaves_correct T E H A _).mpr ⟨.inr b,rfl⟩
  · intro a
    constructor
    · intro ha
      rcases (stageBase_iff T E H A).mp ha with ⟨j,hj,rfl⟩ | ⟨b,hb,rfl⟩
      · exact ⟨_,leaf_tree T E H A (.inl j),(hbase _).mpr (Or.inl ⟨j,hj,rfl⟩),
          copied_single T E H A (.inl j)⟩
      · exact ⟨_,leaf_tree T E H A (.inr b),(hbase _).mpr (Or.inr ⟨b,hb,rfl⟩),
          copied_single T E H A (.inr b)⟩
    · rintro ⟨x,hx,hxm,rfl⟩
      rcases (hbase x).mp hxm with ⟨j,hj,rfl⟩ | ⟨b,hb,rfl⟩
      · exact (stageBase_iff T E H A).mpr (Or.inl ⟨j,hj,(copied_single T E H A (.inl j)).symm⟩)
      · exact (stageBase_iff T E H A).mpr (Or.inr ⟨b,hb,(copied_single T E H A (.inr b)).symm⟩)

theorem stage_codes (B : CodedStages H) (G : ReverseGlobalChoice.Enumeration (N := N))
    (i : N.Ordinal) (hi : T.ordinalFrame.lt T.ordinalFrame.zero i) :
    ∃ I Q, (model T E H A).StageCodes (marker T E H A i) I Q := by
  obtain ⟨_,_,h⟩ := stage_support_and_codes T E H A B G i hi
  exact h

end Mereology.AmbientProfileTrees
