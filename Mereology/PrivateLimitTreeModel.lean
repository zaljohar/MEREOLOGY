import Mereology.PrivateLimitProfiles
import Mereology.PrivateLimitNameOrder
import Mereology.AmbientTreeIndices

namespace Mereology.AmbientProfileTrees

open OrdinalStages Paired

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy (HistoryEncoding.payloadCodes (RepresentedCoding.historyEncoding T E) T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "K" => model T E H A
local notation "L" => Paired.Structure.toLanguageStructure (model T E H A)
local notation "mark" => marker T E H A
local notation "P" => (HistoryEncoding.payloadCodes (RepresentedCoding.historyEncoding T E) T)
local notation "O" => T.ordinalFrame

private theorem privateLimit_set_injective : Function.Injective (setOf T E H A) :=
  fun {_ _} h => (RepresentedProfiles.aggregates T E H A).contents_injective
    (copy_injective T E H A h)

private theorem grade_of_type {q : Label H} {e : N.Ordinal}
    (h : LanguageStructure.HasType L (setOf T E H A q) (mark e)) : q.val.1 = e := by
  obtain ⟨r,hr,he⟩ := (typed_set_iff T E H A).mp h
  have eq := privateLimit_set_injective T E H A hr
  exact (congrArg (fun a : Label H => a.val.1) eq).trans (marker_injective T E H A he).symm

private def limitAllocation (hLimit : ∀ q, (O).IsLimit (S.tag q)) : PrivateLimitStages U O :=
  ⟨S.tag, fun _ _ h => S.injective h, S.above, hLimit⟩

private theorem profile_limit_rule (hLimit : ∀ q, (O).IsLimit (S.tag q))
    {q : PotentialLabel N.Ordinal U} (hq : H.admitted q) :
    PrivateLimitRule P (limitAllocation T hLimit) (fun r => (O).lt r.1 q.1 ∧ H.admitted r)
      q.1 q.2 := by
  rcases (H.equation q).mp hq with h | h | ⟨r,he,hr,ht,hp⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨r,he.2,hr,ht,hp⟩))
  · exact Or.inr (Or.inr (Or.inr h))

theorem privateLimit_tree_homogeneity (hLimit : ∀ q, (O).IsLimit (S.tag q)) : (K).Homogeneity := by
  rintro a b ⟨X,⟨Y,hYX⟩,hXa,hAll⟩ A' B' hAa hBA
  obtain ⟨p,rfl,rfl⟩ := (typed_set_iff T E H A).mp hXa
  obtain ⟨q,rfl⟩ := member_in_set T E H A hYX
  obtain ⟨r,rfl,hr⟩ := (typed_set_iff T E H A).mp hAa
  have hpr := marker_injective T E H A hr
  obtain ⟨s,rfl⟩ := member_in_set T E H A hBA
  obtain ⟨q',hq',rfl⟩ := (typed_set_iff T E H A).mp (hAll _ hYX)
  have hAllGrade (v : PotentialLabel N.Ordinal U) (hv : (P).mem v p.val.2) : v.1 = q'.val.1 := by
    let w : Label H := ⟨v,(H.member_earlier p.property hv).2⟩
    exact grade_of_type T E H A (hAll _ ((member_of_set T E H A (a := w)).mpr hv))
  have hq := (member_of_set T E H A).mp hYX
  have hs := (member_of_set T E H A).mp hBA
  have hpRule := profile_limit_rule T E H hLimit p.property
  have hrRule := profile_limit_rule T E H hLimit r.property
  have hsGrade := privateLimitRule_homogeneity P (limitAllocation T hLimit)
    hpRule (show PrivateLimitRule P (limitAllocation T hLimit) _ p.val.1 r.val.2 from
      hpr.symm ▸ hrRule) ⟨q.val,hq⟩ hAllGrade _ hs
  exact (congrArg mark hsGrade) ▸ typed_set T E H A s

private theorem limit_tag_read_unique (B : CodedStages H) (hLimit : ∀ q, (O).IsLimit (S.tag q))
    (a : Label H) (ha : S.Eligible a.val) :
    let e := S.tag a.val
    let t := (O).succ e
    ∀ Y, (K).PrivateLimitRead (mark t) (mark e) (mark (O).zero) Y ↔ Y = setOf T E H A a := by
  let e := S.tag a.val
  let t := (O).succ e
  let root := emptyLabel H (O).zero
  let c := tagLabel H a ha
  let C := treeBase T E H A B
  have hType (i : N.Ordinal) := (type_iff_marker T E H A).mpr ⟨i,rfl⟩
  have hz : (O).lt (O).zero a.val.1 := (O).trans ((O).lt_succ (O).zero) ha.2
  have he := S.above a.val
  have het := (O).lt_succ e
  have hzt := (O).trans hz ((O).trans he het)
  have hRead (Y : Aggregate T E H A) := C.privateLimitRead_iff (Y := Y) (hType e) (hType (O).zero)
    ((marker_below T E H A).mpr het) ((marker_below T E H A).mpr hzt)
  change ∀ Y, (K).PrivateLimitRead (mark t) (mark e) (mark (O).zero) Y ↔ Y = setOf T E H A a
  intro Y
  rw [hRead Y]
  constructor
  · rintro ⟨_,W,Z,hW,hZ,hne,hZW,hYW,hOnly⟩
    obtain ⟨w,rfl,hw⟩ := (typed_set_iff T E H A).mp hW
    have hwe : w.val.1 = e := (marker_injective T E H A hw).symm
    obtain ⟨z,rfl,hz'⟩ := (typed_set_iff T E H A).mp hZ
    have hzr : z = root := root_label_unique z (marker_injective T E H A hz'.symm)
    subst z
    obtain ⟨y,rfl⟩ := member_in_set T E H A hYW
    have hym := (member_of_set T E H A).mp hYW
    have hzm := (member_of_set T E H A).mp hZW
    have hOnly' (q : PotentialLabel N.Ordinal U) (hq : (P).mem q w.val.2) :
        q = (P).root ∨ q = y.val := by
      let q' : Label H := ⟨q,(H.member_earlier w.property hq).2⟩
      exact (hOnly (setOf T E H A q') ((member_of_set T E H A).mpr hq)).imp
        (fun h => congrArg Subtype.val (privateLimit_set_injective T E H A h))
        (fun h => congrArg Subtype.val (privateLimit_set_injective T E H A h))
    have hne' : y.val ≠ (P).root := fun h => hne
      (congrArg (setOf T E H A) (Subtype.ext h.symm : root = y))
    have hwRule := profile_limit_rule T E H hLimit w.property
    have hy := privateLimitRule_tag_read P (limitAllocation T hLimit)
      (show PrivateLimitRule P (limitAllocation T hLimit) _ e w.val.2 from hwe ▸ hwRule)
      hne' (by change (O).lt y.val.1 e; rw [← hwe]; exact (H.member_earlier w.property hym).1) hzm hym hOnly'
    exact congrArg (setOf T E H A) (Subtype.ext hy : y = a)
  · rintro rfl
    refine ⟨(marker_limit_iff T E H A).mpr (hLimit _),
      setOf T E H A c,setOf T E H A root,typed_set T E H A c,typed_set T E H A root,?_,?_,?_,?_⟩
    · intro h
      have h' := congrArg (fun q : Label H => q.val.1) (privateLimit_set_injective T E H A h)
      change (O).zero = a.val.1 at h'
      exact (O).irrefl _ (h' ▸ hz)
    · exact (member_of_set T E H A).mpr (((P).mem_pair ..).mpr (Or.inl rfl))
    · exact (member_of_set T E H A).mpr (((P).mem_pair ..).mpr (Or.inr rfl))
    · intro W hW
      obtain ⟨w,rfl⟩ := member_in_set T E H A hW
      exact (((P).mem_pair ..).mp ((member_of_set T E H A).mp hW)).imp
        (fun h => congrArg (setOf T E H A) (Subtype.ext h : w = root))
        (fun h => congrArg (setOf T E H A) (Subtype.ext h : w = a))

private theorem bounded_marker_type (B : CodedStages H) {i j : N.Ordinal}
    (h : (K).Stage (mark i) (mark j)) :
    (K).IsType (mark j) ∧ (K).toLanguageStructure.Below (mark j) (mark i) := by
  let C := treeBase T E H A B
  have ht := (type_iff_marker T E H A).mpr ⟨j,rfl⟩
  exact ⟨ht,(C.stageAtom_type ht).mp (h _ ⟨ht.1.1,C.partRefl _⟩)⟩

theorem every_profile_privateLimit_name (B : CodedStages H) (hLimit : ∀ q, (O).IsLimit (S.tag q)) (hEnabled : S.enabled = true)
    (a : Label H) : (K).PrivateLimitName (setOf T E H A a) := by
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
  · let e := S.tag a.val
    let t := (O).succ e
    have het := (O).lt_succ e
    have hae := S.above a.val
    have hz := (O).trans ((O).lt_succ z) ((O).trans h ((O).trans hae het))
    have hX := (C.stage_set_iff (typed_set T E H A a)).mpr
      ((marker_below T E H A).mpr ((O).trans hae het))
    exact ⟨mark t,mark e,mark z,ht t,ht e,Hz,(marker_below T E H A).mpr het,
      (marker_below T E H A).mpr hz,hX,
      Or.inr (Or.inr (Or.inr (limit_tag_read_unique T E H A B hLimit a ⟨hEnabled,h⟩)))⟩

theorem tree_privateLimit_theory (B : CodedStages H) (hLimit : ∀ q, (O).IsLimit (S.tag q)) (hEnabled : S.enabled = true) :
    PrivateLimitTheory K where
  toBaseTheory := treeBase T E H A B
  homogeneity := privateLimit_tree_homogeneity T E H A hLimit
  naming := by
    intro X hX
    obtain ⟨a,rfl⟩ := labeled_eq_set T E H A hX
    exact every_profile_privateLimit_name T E H A B hLimit hEnabled a


end Mereology.AmbientProfileTrees
