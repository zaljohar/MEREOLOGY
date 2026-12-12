import Mereology.AmbientTreeNames
import Mereology.AmbientTreeIndices

namespace Mereology.Paired

universe u
variable {D : Type u} (M : Structure D)

namespace Structure

/-- The type fibre of a stage. -/
def TypeFibre (t e X : D) : Prop :=
  M.Stage t e ∧ M.Stage t X ∧ M.toLanguageStructure.HasType X e

/-- Domain projection of stage membership. -/
def Occupied (t X : D) : Prop :=
  ∃ Y, M.Stage t Y ∧ M.toLanguageStructure.Member Y X

def EmptyFibre (t e X : D) : Prop :=
  M.TypeFibre t e X ∧ ¬ M.Occupied t X

def NonemptyFibre (t e X : D) : Prop :=
  M.TypeFibre t e X ∧ M.Occupied t X

/-- Join two membership edges with their respective type fibres. -/
def StageMixed (t C : D) : Prop :=
  ∃ a b e f, M.TypeFibre t e a ∧ M.TypeFibre t f b ∧ e ≠ f ∧
    M.toLanguageStructure.Member a C ∧ M.toLanguageStructure.Member b C

/-- Read the tag fibre by a join, exclusion of the root, and projection. -/
def TagRead (t e z X : D) : Prop :=
  M.Stage t X ∧ ∃ C A, M.TypeFibre t e C ∧ M.StageMixed t C ∧
    M.TypeFibre t z A ∧ X ≠ A ∧ M.toLanguageStructure.Member X C

/-- One fixed operation must return exactly the named object. -/
def OperationalName (X : D) : Prop :=
  ∃ t e z, M.IsType t ∧ M.IsType e ∧ M.Zero z ∧
    M.toLanguageStructure.Below e t ∧ M.toLanguageStructure.Below z t ∧ M.Stage t X ∧
    ((e = z ∧ ∀ Y, M.TypeFibre t e Y ↔ Y = X) ∨
     (M.Next z e ∧ ∀ Y, M.EmptyFibre t e Y ↔ Y = X) ∨
     (M.Next z e ∧ ∀ Y, M.NonemptyFibre t e Y ↔ Y = X) ∨
     (∀ Y, M.TagRead t e z Y ↔ Y = X))

/-- The fixed-operation naming sentence. -/
def OperationalNaming : Prop :=
  ∀ X, M.toLanguageStructure.Labeled X → M.OperationalName X

end Structure

structure OperationalTheory : Prop extends BaseTheory M where
  naming : M.OperationalNaming

namespace BaseTheory

variable {M} (T : BaseTheory M)
include T

theorem typeFibre_iff {t : D} {e X : {Y // M.Stage t Y}} :
    M.TypeFibre t e.val X.val ↔ (M.atStage t).toLanguageStructure.HasType X e :=
  ⟨fun h => T.stage_type_iff.mpr h.2.2, fun h => ⟨e.property, X.property, T.stage_type_iff.mp h⟩⟩

theorem occupied_iff {t : D} {X : {Y // M.Stage t Y}} :
    M.Occupied t X.val ↔ ∃ Y, (M.atStage t).toLanguageStructure.Member Y X :=
  ⟨fun ⟨Y,hY,h⟩ => ⟨⟨Y,hY⟩,T.stage_member_iff.mpr h⟩,
    fun ⟨Y,h⟩ => ⟨Y.val,Y.property,T.stage_member_iff.mp h⟩⟩

theorem stageMixed_iff {t : D} {C : {Y // M.Stage t Y}} :
    M.StageMixed t C.val ↔ (M.atStage t).toLanguageStructure.Mixed C := by
  constructor
  · rintro ⟨a,b,e,f,ha,hb,hn,hac,hbc⟩
    refine ⟨⟨a,ha.2.1⟩,⟨b,hb.2.1⟩,⟨e,ha.1⟩,⟨f,hb.1⟩,
      T.stage_member_iff.mpr hac,T.stage_member_iff.mpr hbc,
      T.typeFibre_iff.mp ha,T.typeFibre_iff.mp hb,?_⟩
    exact fun eq => hn (congrArg Subtype.val eq)
  · rintro ⟨a,b,e,f,hac,hbc,ha,hb,hn⟩
    exact ⟨a.val,b.val,e.val,f.val,T.typeFibre_iff.mpr ha,T.typeFibre_iff.mpr hb,
      fun eq => hn (Subtype.ext eq),T.stage_member_iff.mp hac,T.stage_member_iff.mp hbc⟩

theorem tagRead_iff {t : D} {e z X : {Y // M.Stage t Y}} :
    M.TagRead t e.val z.val X.val ↔
      (M.atStage t).toLanguageStructure.NamedAtTag e z X := by
  constructor
  · rintro ⟨_,C,A,hC,hMix,hA,hne,hm⟩
    exact ⟨⟨C,hC.2.1⟩,⟨A,hA.2.1⟩,T.typeFibre_iff.mp hC,
      T.stageMixed_iff.mp hMix,T.typeFibre_iff.mp hA,
      fun eq => hne (congrArg Subtype.val eq),T.stage_member_iff.mpr hm⟩
  · rintro ⟨C,A,hC,hMix,hA,hne,hm⟩
    exact ⟨X.property,C.val,A.val,T.typeFibre_iff.mpr hC,T.stageMixed_iff.mpr hMix,
      T.typeFibre_iff.mpr hA,fun eq => hne (Subtype.ext eq),T.stage_member_iff.mp hm⟩

end BaseTheory
end Mereology.Paired

namespace Mereology.AmbientProfileTrees

open OrdinalStages Paired

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "K" => model T E H A
local notation "mark" => marker T E H A

private theorem bounded_marker_type (B : CodedStages H) {i j : N.Ordinal}
    (h : (K).Stage (mark i) (mark j)) :
    (K).IsType (mark j) ∧ (K).toLanguageStructure.Below (mark j) (mark i) := by
  let C := treeBase T E H A B
  have ht := (type_iff_marker T E H A).mpr ⟨j,rfl⟩
  exact ⟨ht,(C.stageAtom_type ht).mp (h _ ⟨ht.1.1,C.partRefl _⟩)⟩

theorem every_profile_operational_name (B : CodedStages H) (hSucc : S.SuccessorTags) (hEnabled : S.enabled = true)
    (a : Label H) : (K).OperationalName (setOf T E H A a) := by
  let C := treeBase T E H A B
  let z := T.ordinalFrame.zero
  let one := T.ordinalFrame.succ z
  have Hz := zero T E H A
  have ht (t : N.Ordinal) := (type_iff_marker T E H A).mpr ⟨t,rfl⟩
  have liftName {t X : Aggregate T E H A} (hX : (K).Stage t X)
      {p : Aggregate T E H A → Prop} (stage : ∀ Y, p Y → (K).Stage t Y)
      (h : ∀ Y : {Y // (K).Stage t Y}, p Y.val ↔ Y.val = X) :
      ∀ Y, p Y ↔ Y = X :=
    fun Y => ⟨fun hy => (h ⟨Y,stage Y hy⟩).mp hy,
      fun he => (h ⟨Y,he.symm ▸ hX⟩).mpr he⟩
  rcases T.ordinalFrame.trichotomy a.val.1 one with h | h | h
  · have hzero := ((T.ordinalFrame.below_succ a.val.1 z).mp h).resolve_right (T.ordinalFrame.zero_least _)
    have he := root_label_unique a hzero
    subst a
    obtain ⟨t,htz,e,he,hName⟩ := bounded_root_name T E H A B
    have hb := (marker_below T E H A).mpr htz
    have hX := (C.stage_set_iff (typed_set T E H A (emptyLabel H z))).mpr hb
    refine ⟨mark t,e.val,mark z,ht t,he.symm ▸ Hz.1,Hz,he.symm ▸ hb,hb,hX,Or.inl ⟨he,?_⟩⟩
    exact liftName hX (fun _ hY => hY.2.1) fun Y => C.typeFibre_iff.trans (hName Y)
  · obtain ⟨t,htz,e,he,b,hName⟩ := bounded_first_grade_name T E H A B a h
    have hb := bounded_marker_type T E H A B (he ▸ e.property)
    have hX := (C.stage_set_iff (typed_set T E H A a)).mpr hb.2
    refine ⟨mark t,e.val,mark z,ht t,he.symm ▸ hb.1,Hz,he.symm ▸ hb.2,
      (marker_below T E H A).mpr htz,hX,Or.inr ?_⟩
    have hNext := (next_iff T E H A (i := z)).mpr (he.trans (congrArg mark h))
    cases b with
    | false =>
      refine Or.inl ⟨hNext,liftName hX (fun _ hY => hY.1.2.1) fun Y => ?_⟩
      exact (and_congr C.typeFibre_iff (not_congr C.occupied_iff)).trans
        ((and_congr Iff.rfl (by simp)).trans (hName Y))
    | true =>
      refine Or.inr (Or.inl ⟨hNext,liftName hX (fun _ hY => hY.1.2.1) fun Y => ?_⟩)
      exact (and_congr C.typeFibre_iff C.occupied_iff).trans
        ((and_congr Iff.rfl (by simp)).trans (hName Y))
  · obtain ⟨t,htz,e,r,he,hr,hName⟩ := bounded_private_tag_name T E H A B hSucc a ⟨hEnabled,h⟩
    have hb := bounded_marker_type T E H A B (he ▸ e.property)
    have hBelow := T.ordinalFrame.trans (S.above a.val) ((marker_below T E H A).mp hb.2)
    have hX := (C.stage_set_iff (typed_set T E H A a)).mpr ((marker_below T E H A).mpr hBelow)
    refine ⟨mark t,e.val,r.val,ht t,he.symm ▸ hb.1,hr.symm ▸ Hz,he.symm ▸ hb.2,
      hr.symm ▸ (marker_below T E H A).mpr htz,hX,Or.inr (Or.inr (Or.inr ?_))⟩
    exact liftName hX (fun _ hY => hY.1) fun Y => C.tagRead_iff.trans (hName Y)

theorem tree_operational_theory (B : CodedStages H) (hSucc : S.SuccessorTags) (hEnabled : S.enabled = true) :
    OperationalTheory K where
  toBaseTheory := treeBase T E H A B
  naming := by
    intro X hX
    obtain ⟨a,rfl⟩ := labeled_eq_set T E H A hX
    exact every_profile_operational_name T E H A B hSucc hEnabled a

end Mereology.AmbientProfileTrees

namespace Mereology.KelleyMorse

open OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

theorem finite_tree_operational (T : KelleyMorse N) (hGC : N.GlobalChoice) :
    ∃ (D : Type u) (M : Paired.Structure D), Paired.OperationalTheory M := by
  obtain ⟨g,hf,hb⟩ := hGC
  let G : ReverseGlobalChoice.Enumeration (N := N) := ⟨g,hf,hb⟩
  let C := T.toAxioms
  let E := ReverseGlobalChoice.coding C G
  let S := ReverseGlobalChoice.tags C G
  let H := RepresentedHistories.hierarchy C E S
  obtain ⟨a,ha⟩ := RepresentedHistories.admittedClass C E S
  let A : RepresentedProfiles.Admission C E H := ⟨a,ha⟩
  let B := (E.historyEncoding C).codedStages C S.scheme (RepresentedHistories.classRepresentations C E S)
  exact ⟨_,_,AmbientProfileTrees.tree_operational_theory C E H A B (ReverseGlobalChoice.tags_successor C G) rfl⟩

end Mereology.KelleyMorse
