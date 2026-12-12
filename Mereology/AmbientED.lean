import Mereology.AmbientFiniteSatisfaction
import Mereology.AmbientTreeNames
import Mereology.OperationalNames

namespace Mereology.AmbientProfileTrees

open OrdinalStages
open AmbientTreeAggregates (singleton tuple)

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "K" => model T E H A
local notation "P" => leaves T E H A
local notation "mark" => marker T E H A

/-- A bounded name, with spare slots padded by bounded type parameters.
The distinguished position zero is rebound to the candidate. -/
def BoundedName (X : Aggregate T E H A) : Prop :=
  ∃ i : N.Ordinal, T.ordinalFrame.lt T.ordinalFrame.zero i ∧ (K).Stage (mark i) X ∧
    ∃ f : Paired.Formula, ∃ v : Nat → {Y // (K).Stage (mark i) Y},
      (∀ j, 0 < j → (K).IsType (v j).val ∧ (K).toLanguageStructure.Below (v j).val (mark i)) ∧
      ∀ Y, f.realize ((K).atStage (mark i)) (assign v 0 Y) ↔ Y.val = X

theorem ED_of_bounded_name (B : CodedStages H) (G : ReverseGlobalChoice.Enumeration (N := N))
    {X : Aggregate T E H A} (hX : (K).toLanguageStructure.Labeled X)
    (h : BoundedName T E H A X) : (K).EmptyLabelDefinable X := by
  classical
  obtain ⟨i,hi,stageX,f,v,hv,hName⟩ := h
  let t := mark i
  obtain ⟨bound,hBound,I,Q,hCodes⟩ := stage_support_and_codes T E H A B G i hi
  obtain ⟨ω,hω,hLeast⟩ := T.exists_least_nonzero_limit
  let w := mark ω
  let J := finiteIndices T E H A ω hω
  let z := J.token 0
  let hz := J.valid 0
  let num := fun n => singleton T P (J.valid n)
  have hnmark (n : Nat) : num n = mark (T.ordinalFrame.numeral n) :=
    (copied_single T E H A (.inl (T.ordinalFrame.numeral n))).symm
  have hZero : (K).Zero (singleton T P hz) := by
    change (K).Zero (num 0)
    rw [hnmark]
    exact zero T E H A
  have hLeaf : ∃ x, z = AmbientFiniteTrees.leaf T x := ⟨_,rfl⟩
  obtain ⟨m,hm,hFit⟩ := f.exists_width 1
  let k := m-1
  have hk : k+1 = m := by omega
  obtain ⟨F,Truth,r,hF,hTruth,hTruthAt⟩ := finite_satisfaction T E H A (treeBase T E H A B)
    hBound J hz rfl hLeaf hZero.1 I Q hCodes f m hFit
  have pick (j : Nat) :
      ∃ x, ∃ ht : AmbientFiniteTrees.Tree T P x, (K).Decode t I Q (singleton T P ht) (v (j+1)).val := by
    obtain ⟨a,ha,_⟩ := hCodes.1 (v (j+1)).val (v (j+1)).property
    obtain ⟨x,ht,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) ha.1.1
    exact ⟨x,ht,ha⟩
  let code := fun j => (pick j).choose
  have codeTree (j : Nat) : AmbientFiniteTrees.Tree T P (code j) := (pick j).choose_spec.choose
  have codeDec (j : Nat) : (K).Decode t I Q (singleton T P (codeTree j)) (v (j+1)).val :=
    (pick j).choose_spec.choose_spec
  let xs := List.ofFn (fun j : Fin k => code j.val)
  have len : xs.length = k := List.length_ofFn
  have entry (j : Nat) (hj : j < xs.length) : xs[j] = code j := List.getElem_ofFn ..
  have all (x : U) (hx : x ∈ xs) : AmbientTreeAggregates.covers T P I x := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact (AmbientTreeAggregates.singleton_atomicPart (labels T E H A) (codeTree j.val)).mp (codeDec j.val).1
  let raw := tuple (T := T) z xs
  let hr := AmbientTreeAggregates.tuple_tree hz xs (fun x hx => I.property.2 x (all x hx))
  have hTuple : (K).TypeTuple t (singleton T P hz) w I Q (num k) (singleton T P hr) := by
    rw [← len]
    refine AmbientTreeAggregates.tuple_parameters (labels T E H A) J hz rfl t I Q xs all ?_
    intro n hn
    have e := entry n hn
    let ht : AmbientFiniteTrees.Tree T P xs[n] := e.symm ▸ codeTree n
    have hEq : singleton T P ht = singleton T P (codeTree n) :=
      AmbientTreeAggregates.ext T P fun y => (AmbientTreeAggregates.singleton_covers T P ht y).trans
        ((show y = xs[n] ↔ y = code n from by rw [e]).trans
          (AmbientTreeAggregates.singleton_covers T P (codeTree n) y).symm)
    exact ⟨ht,(v (n+1)).val,hEq.symm ▸ codeDec n,(hv _ (by omega)).1,(hv _ (by omega)).2⟩
  refine ⟨hX,t,singleton T P hz,w,fun j => num j.val,I,Q,num k,singleton T P hr,F,r,Truth,num m,
    (type_iff_marker T E H A).mpr ⟨i,rfl⟩,stageX,hCodes,hZero,omega_of_least T E H A hω hLeast,
    rfl,?_,hTuple,?_,hF,hTruth,?_⟩
  · intro j
    exact (J.next j.val _).mpr rfl
  · exact (J.next k _).mpr (congrArg num hk.symm)
  · intro Y hY a ha
    obtain ⟨u,hu,rfl⟩ := AmbientTreeAggregates.atom_exists_singleton (labels T E H A) ha.1.1
    let ys := u :: xs
    have lenY : ys.length = m := by simp [ys,len,hk]
    let y : {X // (K).Stage t X} := ⟨Y,hY⟩
    have hDecoded : DecodedAssignment T E H A t I Q ys (assign v 0 y) := by
      intro j hj
      cases j with
      | zero => exact ⟨hu,by simpa [y,ys] using ha⟩
      | succ j =>
        have hj' : j < xs.length := by simpa [ys] using hj
        have e := entry j hj'
        have eb : ys[j+1] = code j := e
        let ht : AmbientFiniteTrees.Tree T P ys[j+1] := eb.symm ▸ codeTree j
        have hEq : singleton T P ht = singleton T P (codeTree j) :=
          AmbientTreeAggregates.ext T P fun x => (AmbientTreeAggregates.singleton_covers T P ht x).trans
            ((show x = ys[j+1] ↔ x = code j from by rw [eb]).trans
              (AmbientTreeAggregates.singleton_covers T P (codeTree j) x).symm)
        exact ⟨ht,by simpa using hEq.symm ▸ codeDec j⟩
    let ht : AmbientFiniteTrees.Tree T P (tuple (T := T) z ys) :=
      AmbientFiniteTrees.tree_branch T hu hr
    have hp : (K).pair (singleton T P hu) (singleton T P hr) (singleton T P ht) :=
      (AmbientTreeAggregates.pair_singleton (labels T E H A) hu hr ht).mpr rfl
    have hh := (hTruthAt ys lenY (assign v 0 y) hDecoded ht).trans (hName y)
    constructor
    · rintro ⟨p,hp',ht'⟩
      have e := (treeBase T E H A B).pairFunctional hp' hp
      exact hh.mp (e ▸ ht')
    · intro h
      exact ⟨_,hp,hh.mpr h⟩

private theorem bounded_type_of_stage_marker (B : CodedStages H) {i j : N.Ordinal}
    (h : (K).Stage (mark i) (mark j)) :
    (K).IsType (mark j) ∧ (K).toLanguageStructure.Below (mark j) (mark i) := by
  let C := treeBase T E H A B
  have ht := (type_iff_marker T E H A).mpr ⟨j,rfl⟩
  exact ⟨ht,(C.stageAtom_type ht).mp (h _ ⟨ht.1.1,C.partRefl _⟩)⟩

private theorem name_from_bare (B : CodedStages H) {i : N.Ordinal}
    (hi : T.ordinalFrame.lt T.ordinalFrame.zero i) {X : Aggregate T E H A}
    (hX : (K).Stage (mark i) X)
    (tag root : {Y // (K).Stage (mark i) Y}) {j k : N.Ordinal}
    (htag : tag.val = mark j) (hroot : root.val = mark k)
    (p : OpenFormula {Y // (K).Stage (mark i) Y} 3) (hp : p.bare = true)
    (h : ∀ Y, p.eval ((K).atStage (mark i)).toLanguageStructure
      (OpenFormula.namingValuation tag root Y) ↔ Y.val = X) :
    BoundedName T E H A X := by
  let v (n : Nat) := if n = 2 then tag else root
  have btag := htag.symm ▸ bounded_type_of_stage_marker T E H A B (htag ▸ tag.property)
  have broot := hroot.symm ▸ bounded_type_of_stage_marker T E H A B (hroot ▸ root.property)
  obtain ⟨f,hf⟩ := OpenFormula.bare_numbered (M := ((K).atStage (mark i)).toLanguageStructure) hp
  refine ⟨i,hi,hX,Paired.Formula.ofOriginal f,v,?_ ,?_⟩
  · intro n _
    by_cases e : n = 2
    · simpa only [v,if_pos e] using btag
    · simpa only [v,if_neg e] using broot
  · intro Y
    refine (Paired.Formula.ofOriginal_correct f _).trans ((hf _ _ ?_).trans (h Y))
    intro n
    refine Fin.cases rfl (fun m => Fin.cases rfl (fun j => Fin.cases rfl (fun q => Fin.elim0 q) j) m) n

private def typeFormula {D : Type u} (M : LanguageStructure D) :
    Defined M 3 (fun v => M.HasType (v 2) (v 0)) := by open_formula

private def membersFormula {D : Type u} (M : LanguageStructure D) :
    Defined M 3 (fun v => M.HasType (v 2) (v 0) ∧ ∃ X, M.Member X (v 2)) := by open_formula

private def noMembersFormula {D : Type u} (M : LanguageStructure D) :
    Defined M 3 (fun v => M.HasType (v 2) (v 0) ∧ ¬ ∃ X, M.Member X (v 2)) := by open_formula

private def privateTagFormula {D : Type u} (M : LanguageStructure D) :
    Defined M 3 (fun v => M.NamedAtTag (v 0) (v 1) (v 2)) := by open_formula

theorem every_profile_bounded_name (B : CodedStages H) (hSucc : S.SuccessorTags) (hEnabled : S.enabled = true)
    (a : Label H) : BoundedName T E H A (setOf T E H A a) := by
  let C := treeBase T E H A B
  let z := T.ordinalFrame.zero
  let one := T.ordinalFrame.succ z
  rcases T.ordinalFrame.trichotomy a.val.1 one with h | h | h
  · have hzero := ((T.ordinalFrame.below_succ a.val.1 z).mp h).resolve_right (T.ordinalFrame.zero_least _)
    have he := root_label_unique a hzero
    subst a
    obtain ⟨t,ht,e,he,hName⟩ := bounded_root_name T E H A B
    have hb := (bounded_type_of_stage_marker T E H A B (he ▸ e.property)).2
    have hStage := (C.stage_set_iff (typed_set T E H A (emptyLabel H z))).mpr hb
    exact name_from_bare T E H A B ht hStage e e he he
      (typeFormula ((K).atStage (mark t)).toLanguageStructure).formula (by rfl)
      (fun Y => ((typeFormula ((K).atStage (mark t)).toLanguageStructure).correct _).trans (hName Y))
  · obtain ⟨t,ht,e,he,b,hName⟩ := bounded_first_grade_name T E H A B a h
    have hb := (bounded_type_of_stage_marker T E H A B (he ▸ e.property)).2
    have hStage := (C.stage_set_iff (typed_set T E H A a)).mpr hb
    cases b with
    | false =>
      exact name_from_bare T E H A B ht hStage e e he he
        (noMembersFormula ((K).atStage (mark t)).toLanguageStructure).formula (by rfl)
        (fun Y => ((noMembersFormula ((K).atStage (mark t)).toLanguageStructure).correct _).trans
          (by
            have h0 : OpenFormula.namingValuation e e Y 0 = e := rfl
            have h2 : OpenFormula.namingValuation e e Y 2 = Y := rfl
            simpa [h0,h2] using hName Y))
    | true =>
      exact name_from_bare T E H A B ht hStage e e he he
        (membersFormula ((K).atStage (mark t)).toLanguageStructure).formula (by rfl)
        (fun Y => ((membersFormula ((K).atStage (mark t)).toLanguageStructure).correct _).trans
          (by
            have h0 : OpenFormula.namingValuation e e Y 0 = e := rfl
            have h2 : OpenFormula.namingValuation e e Y 2 = Y := rfl
            simpa [h0,h2] using hName Y))
  · obtain ⟨t,ht,tag,root,htag,hroot,hName⟩ :=
      bounded_private_tag_name T E H A B hSucc a ⟨hEnabled,h⟩
    have hb := (bounded_type_of_stage_marker T E H A B (htag ▸ tag.property)).2
    have hBelow := T.ordinalFrame.trans (S.above a.val) ((marker_below T E H A).mp hb)
    have hStage := (C.stage_set_iff (typed_set T E H A a)).mpr ((marker_below T E H A).mpr hBelow)
    exact name_from_bare T E H A B ht hStage tag root htag hroot
      (privateTagFormula ((K).atStage (mark t)).toLanguageStructure).formula (by rfl)
      (fun Y => ((privateTagFormula ((K).atStage (mark t)).toLanguageStructure).correct _).trans (hName Y))

/-- Convert a fixed operational name to the legacy ED certificate in this
ambient construction, using its stage-code and finite-table theorems. -/
theorem operational_name_to_ED (B : CodedStages H) (G : ReverseGlobalChoice.Enumeration (N := N))
    {X : Aggregate T E H A} (hX : (K).toLanguageStructure.Labeled X)
    (h : (K).OperationalName X) : (K).EmptyLabelDefinable X := by
  obtain ⟨t,e,z,ht,he,hz,het,hzt,hstage,hn⟩ := h
  obtain ⟨i,rfl⟩ := (type_iff_marker T E H A).mp ht
  obtain ⟨j,ej⟩ := (type_iff_marker T E H A).mp he
  obtain ⟨k,ek⟩ := (type_iff_marker T E H A).mp hz.1
  let C := treeBase T E H A B
  let ev : {Y // (K).Stage (mark i) Y} :=
    ⟨e,Paired.BaseTheory.stage_of_atom ((C.stageAtom_type he).mpr het)⟩
  let zv : {Y // (K).Stage (mark i) Y} :=
    ⟨z,Paired.BaseTheory.stage_of_atom ((C.stageAtom_type hz.1).mpr hzt)⟩
  have hk := (marker_below T E H A).mp (ek ▸ hzt)
  have hi : T.ordinalFrame.lt T.ordinalFrame.zero i := by
    rcases T.ordinalFrame.zero_min k with eq | lt
    · exact eq ▸ hk
    · exact T.ordinalFrame.trans lt hk
  apply ED_of_bounded_name T E H A B G hX
  let L := ((K).atStage (mark i)).toLanguageStructure
  rcases hn with ⟨_,htype⟩ | ⟨_,hempty⟩ | ⟨_,hmem⟩ | htag
  · exact name_from_bare T E H A B hi hstage ev zv ej ek (typeFormula L).formula (by rfl)
      fun Y => ((typeFormula L).correct _).trans (C.typeFibre_iff.symm.trans (htype Y.val))
  · exact name_from_bare T E H A B hi hstage ev zv ej ek (noMembersFormula L).formula (by rfl)
      fun Y => ((noMembersFormula L).correct _).trans
        ((and_congr C.typeFibre_iff.symm (not_congr C.occupied_iff.symm)).trans (hempty Y.val))
  · exact name_from_bare T E H A B hi hstage ev zv ej ek (membersFormula L).formula (by rfl)
      fun Y => ((membersFormula L).correct _).trans
        ((and_congr C.typeFibre_iff.symm C.occupied_iff.symm).trans (hmem Y.val))
  · exact name_from_bare T E H A B hi hstage ev zv ej ek (privateTagFormula L).formula (by rfl)
      fun Y => ((privateTagFormula L).correct _).trans (C.tagRead_iff.symm.trans (htag Y.val))

theorem full_tree_theory (B : CodedStages H) (G : ReverseGlobalChoice.Enumeration (N := N))
    (hSucc : S.SuccessorTags) (hEnabled : S.enabled = true) : Paired.Theory K where
  toBaseTheory := treeBase T E H A B
  emptyLabelDefinability := by
    intro X hX
    obtain ⟨a,rfl⟩ := labeled_eq_set T E H A hX
    exact ED_of_bounded_name T E H A B G hX (every_profile_bounded_name T E H A B hSucc hEnabled a)

end Mereology.AmbientProfileTrees

namespace Mereology.KelleyMorse

open OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

/-- Relative model existence for the paired theory with its internal ED
axiom, from Kelley–Morse with represented Global Choice. -/
theorem finite_tree_full (T : KelleyMorse N) (hGC : N.GlobalChoice) :
    ∃ (D : Type u) (M : Paired.Structure D), Paired.Theory M := by
  obtain ⟨g,hf,hb⟩ := hGC
  let G : ReverseGlobalChoice.Enumeration (N := N) := ⟨g,hf,hb⟩
  let C := T.toAxioms
  let E := ReverseGlobalChoice.coding C G
  let S := ReverseGlobalChoice.tags C G
  let H := RepresentedHistories.hierarchy C E S
  obtain ⟨a,ha⟩ := RepresentedHistories.admittedClass C E S
  let A : RepresentedProfiles.Admission C E H := ⟨a,ha⟩
  let B := (E.historyEncoding C).codedStages C S.scheme (RepresentedHistories.classRepresentations C E S)
  exact ⟨_,_,AmbientProfileTrees.full_tree_theory C E H A B G (ReverseGlobalChoice.tags_successor C G) rfl⟩

end Mereology.KelleyMorse
