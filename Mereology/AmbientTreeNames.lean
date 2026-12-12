import Mereology.AmbientTreeBase
import Mereology.PairedTruth

namespace Mereology.AmbientProfileTrees

open OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "K" => model T E H A
local notation "L" => Paired.Structure.toLanguageStructure (model T E H A)
local notation "mark" => marker T E H A

private theorem setOf_injective : Function.Injective (setOf T E H A) :=
  fun {_ _} h => (RepresentedProfiles.aggregates T E H A).contents_injective
    (copy_injective T E H A h)

private theorem same_grade {a b : Label H} {e : Aggregate T E H A}
    (h : LanguageStructure.HasType L (setOf T E H A a) e) (he : e = mark b.val.1) :
    a.val.1 = b.val.1 := by
  obtain ⟨c,hc,ec⟩ := (typed_set_iff T E H A).mp h
  have hca := (setOf_injective T E H A hc).symm
  subst c
  exact marker_injective T E H A (ec.symm.trans he)

private theorem mixed_iff {a : Label H} :
    LanguageStructure.Mixed L (setOf T E H A a) ↔
      ∃ b c : Label H, ((E.historyEncoding T).payloadCodes T).mem b.val a.val.2 ∧
        ((E.historyEncoding T).payloadCodes T).mem c.val a.val.2 ∧ b.val.1 ≠ c.val.1 := by
  constructor
  · rintro ⟨X,Y,i,j,hX,hY,hi,hj,hne⟩
    obtain ⟨b,rfl,rfl⟩ := (typed_set_iff T E H A).mp hi
    obtain ⟨c,rfl,rfl⟩ := (typed_set_iff T E H A).mp hj
    exact ⟨b,c,(member_of_set T E H A).mp hX,(member_of_set T E H A).mp hY,
      fun e => hne (congrArg mark e)⟩
  · rintro ⟨b,c,hb,hc,hne⟩
    exact ⟨setOf T E H A b,setOf T E H A c,mark b.val.1,mark c.val.1,
      (member_of_set T E H A).mpr hb,(member_of_set T E H A).mpr hc,
      typed_set T E H A b,typed_set T E H A c,fun e => hne (marker_injective T E H A e)⟩

private theorem root_unique {X : Aggregate T E H A}
    (h : LanguageStructure.HasType L X (mark T.ordinalFrame.zero)) :
    X = setOf T E H A (emptyLabel H T.ordinalFrame.zero) := by
  obtain ⟨a,rfl,ha⟩ := (typed_set_iff T E H A).mp h
  exact congrArg (setOf T E H A) (root_label_unique a (marker_injective T E H A ha.symm))

/-- For every profile with a private tag, the original naming test
identifies it uniquely in an actual bounded finite-tree stage. -/
theorem bounded_private_tag_name (B : CodedStages H) (hSucc : S.SuccessorTags) (a : Label H) (ha : S.Eligible a.val) :
    ∃ t : N.Ordinal, T.ordinalFrame.lt T.ordinalFrame.zero t ∧
      ∃ tag root : {Y // (K).Stage (mark t) Y},
        tag.val = mark (S.tag a.val) ∧ root.val = mark T.ordinalFrame.zero ∧
        ∀ Y : {Z // (K).Stage (mark t) Z},
          LanguageStructure.NamedAtTag ((K).atStage (mark t)).toLanguageStructure tag root Y ↔
            Y.val = setOf T E H A a := by
  let root := emptyLabel H T.ordinalFrame.zero
  let c := tagLabel H a ha
  let t := T.ordinalFrame.succ c.val.1
  have htag : T.ordinalFrame.lt c.val.1 t := T.ordinalFrame.lt_succ _
  have hc : T.ordinalFrame.lt a.val.1 c.val.1 := S.above a.val
  have hzero : T.ordinalFrame.lt T.ordinalFrame.zero a.val.1 :=
    T.ordinalFrame.trans (T.ordinalFrame.lt_succ _) ha.2
  have ht := T.ordinalFrame.trans hzero (T.ordinalFrame.trans hc htag)
  refine ⟨t,ht,?_⟩
  have hC := typed_set T E H A c
  have hR := typed_set T E H A root
  have hA := typed_set T E H A a
  have Hroot : ∀ Y, LanguageStructure.HasType L Y (mark T.ordinalFrame.zero) →
      Y = setOf T E H A root := fun _ => root_unique T E H A
  have Hmixed : ∀ Y, LanguageStructure.HasType L Y (mark c.val.1) →
      LanguageStructure.Mixed L Y → Y = setOf T E H A c := by
    intro Y hY hm
    obtain ⟨b,rfl,hb⟩ := (typed_set_iff T E H A).mp hY
    have hg : b.val.1 = S.tag a.val := marker_injective T E H A hb.symm
    obtain ⟨p,q,hp,hq,hne⟩ := (mixed_iff T E H A).mp hm
    have ep := H.tag_stage_mixed hSucc b.property hg ⟨p.val,q.val,hp,hq,hne⟩
    exact congrArg (setOf T E H A) (Subtype.ext (Prod.ext hg ep) : b = c)
  have hmemberRoot : LanguageStructure.Member L (setOf T E H A root) (setOf T E H A c) :=
    (member_of_set T E H A).mpr (((E.historyEncoding T).payloadCodes T).mem_pair .. |>.mpr (Or.inl rfl))
  have hmemberA : LanguageStructure.Member L (setOf T E H A a) (setOf T E H A c) :=
    (member_of_set T E H A).mpr (((E.historyEncoding T).payloadCodes T).mem_pair .. |>.mpr (Or.inr rfl))
  have Hmembers (Y : Aggregate T E H A) (hY : LanguageStructure.Member L Y (setOf T E H A c)) :
      Y = setOf T E H A root ∨ Y = setOf T E H A a := by
    obtain ⟨b,rfl⟩ := member_in_set T E H A hY
    have h := (member_of_set T E H A).mp hY
    exact ((((E.historyEncoding T).payloadCodes T).mem_pair ..).mp h).imp
      (fun e => congrArg (setOf T E H A) (Subtype.ext e : b = root))
      (fun e => congrArg (setOf T E H A) (Subtype.ext e : b = a))
  exact (treeBase T E H A B).privateTag_name_in_stage hC hR hA
    ((marker_below T E H A).mpr htag) ((marker_below T E H A).mpr ht)
    ((marker_below T E H A).mpr (T.ordinalFrame.trans hc htag))
    (fun e => T.ordinalFrame.irrefl _ (marker_injective T E H A e ▸ hzero))
    Hmixed Hroot (fun e => T.ordinalFrame.irrefl _
      ((congrArg (fun b : Label H => b.val.1) (setOf_injective T E H A e)) ▸ hzero))
    hmemberRoot hmemberA Hmembers

private theorem stage_has_member_iff (B : CodedStages H) (t : N.Ordinal)
    {Y : {Z // (K).Stage (mark t) Z}} (hY : LanguageStructure.Labeled L Y.val) :
    (∃ X, LanguageStructure.Member ((K).atStage (mark t)).toLanguageStructure X Y) ↔
      ∃ X, LanguageStructure.Member L X Y.val := by
  let C := treeBase T E H A B
  constructor
  · rintro ⟨X,hX⟩
    exact ⟨X.val,C.stage_member_iff.mp hX⟩
  · rintro ⟨X,hX⟩
    obtain ⟨a,ea⟩ := member_in_set T E H A hX
    obtain ⟨c,ec⟩ := labeled_eq_set T E H A hY
    have mem : ((E.historyEncoding T).payloadCodes T).mem a.val c.val.2 :=
      (member_of_set T E H A).mp (ea ▸ ec ▸ hX)
    have hct : T.ordinalFrame.lt c.val.1 t :=
      (marker_below T E H A).mp ((C.stage_set_iff (typed_set T E H A c)).mp (ec ▸ Y.property))
    have hat := T.ordinalFrame.trans (H.member_earlier c.property mem).1 hct
    have hStage := (C.stage_set_iff (typed_set T E H A a)).mpr ((marker_below T E H A).mpr hat)
    exact ⟨⟨X,ea.symm ▸ hStage⟩,C.stage_member_iff.mpr hX⟩

/-- At the least grade, the type test alone is an absolute bounded name. -/
theorem bounded_root_name (B : CodedStages H) :
    ∃ t : N.Ordinal, T.ordinalFrame.lt T.ordinalFrame.zero t ∧
      ∃ e : {Y // (K).Stage (mark t) Y}, e.val = mark T.ordinalFrame.zero ∧
        ∀ Y : {Z // (K).Stage (mark t) Z},
          LanguageStructure.HasType ((K).atStage (mark t)).toLanguageStructure Y e ↔
            Y.val = setOf T E H A (emptyLabel H T.ordinalFrame.zero) := by
  let C := treeBase T E H A B
  let z := T.ordinalFrame.zero
  let t := T.ordinalFrame.succ z
  let a := emptyLabel H z
  have ht := T.ordinalFrame.lt_succ z
  have hX := (C.stage_set_iff (typed_set T E H A a)).mpr ((marker_below T E H A).mpr ht)
  let e : {Y // (K).Stage (mark t) Y} := ⟨mark z,C.stage_part hX (typed_set T E H A a).2.2⟩
  refine ⟨t,ht,e,rfl,fun Y => ⟨fun h => root_unique T E H A (C.stage_type_iff.mp h),?_⟩⟩
  intro h
  exact C.stage_type_iff.mpr (h.symm ▸ typed_set T E H A a)

private theorem first_grade_member_root {a : Label H}
    (ha : a.val.1 = T.ordinalFrame.succ T.ordinalFrame.zero) :
    (∃ X, LanguageStructure.Member L X (setOf T E H A a)) ↔
      LanguageStructure.Member L (setOf T E H A (emptyLabel H T.ordinalFrame.zero)) (setOf T E H A a) := by
  constructor
  · rintro ⟨X,hX⟩
    obtain ⟨b,rfl⟩ := member_in_set T E H A hX
    have hOld := (member_of_set T E H A).mp hX
    have e := H.admitted_first_successor (show H.admitted (T.ordinalFrame.succ T.ordinalFrame.zero,a.val.2)
      from (show a.val = (T.ordinalFrame.succ T.ordinalFrame.zero,a.val.2) from Prod.ext ha rfl) ▸ a.property)
      b.val hOld
    apply (member_of_set T E H A).mpr
    change ((E.historyEncoding T).payloadCodes T).mem ((E.historyEncoding T).payloadCodes T).root a.val.2
    rw [← e]
    exact hOld
  · exact fun h => ⟨_,h⟩

/-- At grade one, the type and the presence of a member form an
absolute bounded name. Both possible Boolean branches are explicit. -/
theorem bounded_first_grade_name (B : CodedStages H) (a : Label H)
    (ha : a.val.1 = T.ordinalFrame.succ T.ordinalFrame.zero) :
    ∃ t : N.Ordinal, T.ordinalFrame.lt T.ordinalFrame.zero t ∧
      ∃ e : {Y // (K).Stage (mark t) Y}, e.val = mark a.val.1 ∧
        ∃ b : Bool, ∀ Y : {Z // (K).Stage (mark t) Z},
          (LanguageStructure.HasType ((K).atStage (mark t)).toLanguageStructure Y e ∧
            ((∃ X, LanguageStructure.Member ((K).atStage (mark t)).toLanguageStructure X Y) ↔ b = true)) ↔
            Y.val = setOf T E H A a := by
  classical
  let C := treeBase T E H A B
  let t := T.ordinalFrame.succ a.val.1
  have ht := T.ordinalFrame.lt_succ a.val.1
  have hStage := (C.stage_set_iff (typed_set T E H A a)).mpr ((marker_below T E H A).mpr ht)
  let e : {Y // (K).Stage (mark t) Y} := ⟨mark a.val.1,C.stage_part hStage (typed_set T E H A a).2.2⟩
  let test := ∃ X, LanguageStructure.Member L X (setOf T E H A a)
  let b := decide test
  have testB : test ↔ b = true := decide_eq_true_iff.symm
  refine ⟨t,T.ordinalFrame.trans (ha.symm ▸ T.ordinalFrame.lt_succ _) ht,e,rfl,b,fun Y => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨c,hc,he⟩ := (typed_set_iff T E H A).mp (C.stage_type_iff.mp h.1)
    have hca := marker_injective T E H A he.symm
    have hg := hca.trans ha
    have hLabeled : LanguageStructure.Labeled L Y.val := (C.stage_type_iff.mp h.1).1
    have hSame := ((first_grade_member_root T E H A hg).symm.trans
      (hc ▸ (stage_has_member_iff T E H A B t hLabeled).symm)).trans
      (h.2.trans (testB.symm.trans (first_grade_member_root T E H A ha)))
    have hOld := (copied_member T E H A).symm.trans (hSame.trans (copied_member T E H A))
    exact hc.trans (congrArg (setOf T E H A)
      (aligned_grade_one (RepresentedProfiles.aggregates T E H A) c a hg ha hOld))
  · intro h
    have hType := h.symm ▸ typed_set T E H A a
    exact ⟨C.stage_type_iff.mpr hType,
      (stage_has_member_iff T E H A B t hType.1).trans (h.symm ▸ testB)⟩

end Mereology.AmbientProfileTrees
