import Mereology.OrdinalStages

namespace Mereology

universe u v
variable {I : Type u} {U : Type v} {O : OrdinalFrame I}
variable {C : PayloadCodes I U O}

/-- Set operations for forming candidate payloads, filtering cofinal
profiles, and inserting individual codes. -/
structure StageSetAlgebra (C : PayloadCodes I U O) where
  gradePower : I → U → U
  mem_gradePower : ∀ i a q, C.mem q (gradePower i a) ↔
    q.1 = i ∧ ∀ r, C.mem r q.2 → C.mem r a
  filterCofinal : I → U → U
  mem_filterCofinal : ∀ i a q, C.mem q (filterCofinal i a) ↔
    C.mem q a ∧ C.StrictlyCofinal q.2 i
  insert : PotentialLabel I U → U → U
  mem_insert : ∀ a b p, C.mem a (insert b p) ↔ a = b ∨ C.mem a p

/-- The direct coded recursion also uses unions of families indexed by
strict predecessor segments. -/
structure StageSets (C : PayloadCodes I U O) extends StageSetAlgebra C where
  earlierUnion : (i : I) → (∀ j, O.lt j i → U) → U
  mem_earlierUnion : ∀ i history q, C.mem q (earlierUnion i history) ↔
    ∃ j, ∃ h : O.lt j i, C.mem q (history j h)

open OrdinalStages in
/-- Set codes for each level and the union of its earlier levels. -/
structure CodedStages {S : PrivateStages U O} (H : Hierarchy C S) where
  levels : I → U
  earlier : I → U
  mem_levels : ∀ i q, C.mem q (levels i) ↔ q.1 = i ∧ (H).admitted q
  mem_earlier : ∀ i q, C.mem q (earlier i) ↔ O.lt q.1 i ∧ (H).admitted q

namespace StageSetAlgebra

variable (B : StageSetAlgebra C) (S : PrivateStages U O)

noncomputable def tagged (i : I) (prior : U) (p : U) : U := by
  classical
  exact if h : ∃ q, S.Eligible q ∧ C.mem q prior ∧ i = S.tag q
    then B.insert (i,C.pair C.root (Classical.choose h)) p else p

theorem mem_tagged {i prior p a} :
    C.mem a (B.tagged S i prior p) ↔ C.mem a p ∨
      ∃ q, S.Eligible q ∧ C.mem q prior ∧ i = S.tag q ∧
        a = (i,C.pair C.root q) := by
  classical
  unfold tagged
  split
  · rename_i h
    rw [B.mem_insert]
    obtain ⟨hh,hmem,he⟩ := Classical.choose_spec h
    constructor
    · exact fun h' => h'.elim (fun e => Or.inr ⟨_,hh,hmem,he,e⟩) Or.inl
    · rintro (ha | ⟨q,_,_,he',e⟩)
      · exact Or.inr ha
      · exact Or.inl ((S.injective (he'.symm.trans he)) ▸ e)
  · rename_i h
    exact ⟨Or.inl, fun h' => h'.resolve_right fun ⟨q,hq,hp,he,_⟩ => h ⟨q,hq,hp,he⟩⟩

end StageSetAlgebra

namespace StageSets

open OrdinalStages
variable (B : StageSets C) (S : PrivateStages U O)
variable (w : WellFounded O.lt)

local notation "H" => wellFoundedHierarchy C S w

private theorem earlier_iff {i q} {history : ∀ j, O.lt j i → U}
    (ih : ∀ j (h : O.lt j i) a, C.mem a (history j h) ↔ a.1 = j ∧ (H).admitted a) :
    C.mem q (B.earlierUnion i history) ↔ O.lt q.1 i ∧ (H).admitted q := by
  rw [B.mem_earlierUnion]
  constructor
  · rintro ⟨j,h,hq⟩
    obtain ⟨e,ha⟩ := (ih j h q).mp hq
    exact ⟨e.symm ▸ h,ha⟩
  · exact fun ⟨h,ha⟩ => ⟨q.1,h,(ih q.1 h q).mpr ⟨rfl,ha⟩⟩

private noncomputable def codeStep (i : I) (prev : ∀ j, O.lt j i → U) : U := by
  classical
  exact if hz : i = O.zero then C.single C.root
    else if hs : ∃ j, i = O.succ j then
      let j := Classical.choose hs
      let hj : O.lt j i := (Classical.choose_spec hs).symm ▸ O.lt_succ j
      B.toStageSetAlgebra.tagged S i (B.earlierUnion i prev) (B.gradePower i (prev j hj))
    else B.toStageSetAlgebra.tagged S i (B.earlierUnion i prev)
      (B.insert (i,C.empty) (B.filterCofinal i (B.gradePower i (B.earlierUnion i prev))))

/-- The recursion carried out in the ambient set codes. -/
noncomputable def levels (i : I) : U := w.fix (B.codeStep S) i

theorem levels_equation (i : I) :
    B.levels S w i = B.codeStep S i (fun j _ => B.levels S w j) :=
  WellFounded.fix_eq _ _ _

/-- The coded stages and the direct ordinal recursion contain exactly the
same profiles. In particular each stage is represented by a set code. -/
theorem levels_correct (i : I) (q : PotentialLabel I U) :
    C.mem q (B.levels S w i) ↔ q.1 = i ∧ (H).admitted q := by
  classical
  induction i using w.induction generalizing q with
  | h i ih =>
    rw [B.levels_equation]
    let prev : ∀ j, O.lt j i → U := fun j _ => B.levels S w j
    have hearlier (q : PotentialLabel I U) :
        C.mem q (B.earlierUnion i prev) ↔ O.lt q.1 i ∧ (H).admitted q :=
      B.earlier_iff S w (fun j hj => ih j hj)
    change C.mem q (B.codeStep S i prev) ↔ _
    unfold codeStep
    split
    · rename_i hz
      subst i
      rw [C.mem_single]
      constructor
      · rintro rfl
        exact ⟨rfl,(H).admitted_empty _⟩
      · rintro ⟨hgrade,hq⟩
        exact Prod.ext hgrade (((H).admitted_root_iff _).mp
          ((Prod.ext hgrade rfl : q = (O.zero,q.2)) ▸ hq))
    · rename_i hz
      split
      · rename_i hs
        let j := Classical.choose hs
        have ej : i = O.succ j := Classical.choose_spec hs
        have hj : O.lt j i := ej.symm ▸ O.lt_succ j
        rw [B.toStageSetAlgebra.mem_tagged,B.mem_gradePower]
        constructor
        · rintro (⟨hgrade,hm⟩ | ⟨a,ha,hm,et,rfl⟩)
          · refine ⟨hgrade,?_⟩
            have h := (H).admitted_successor (j := j)
              (fun a ha => (ih j hj a).mp (hm a ha))
            exact (show (O.succ j,q.2) = q from Prod.ext (hgrade.trans ej).symm rfl) ▸ h
          · exact ⟨rfl,et.symm ▸ (H).admitted_tag ((hearlier a).mp hm).2 ha⟩
        · rintro ⟨hgrade,hq⟩
          rcases ((H).stage_iff i q.2).mp
            ((Prod.ext hgrade rfl : q = (i,q.2)) ▸ hq) with
            ⟨e,_⟩ | ⟨k,ek,h⟩ | ⟨a,ha,hm,et,ep⟩ | ⟨hl,_⟩
          · exact (hz e).elim
          · have e := O.succ_injective (ek.symm.trans ej)
            refine Or.inl ⟨hgrade,fun a ha => (ih j hj a).mpr ?_⟩
            exact ⟨(h a ha).1.trans e,(h a ha).2.2⟩
          · exact Or.inr ⟨a,ha,(hearlier a).mpr hm,et,Prod.ext hgrade ep⟩
          · exact (O.succ_not_limit j (ej ▸ hl)).elim
      · rename_i hs
        have hl : O.IsLimit i :=
          (O.zero_or_succ_or_limit i).resolve_left hz |>.resolve_left hs
        rw [B.toStageSetAlgebra.mem_tagged,B.mem_insert,B.mem_filterCofinal,B.mem_gradePower]
        constructor
        · rintro ((rfl | ⟨⟨hgrade,hm⟩,hc⟩) | ⟨a,ha,hm,et,rfl⟩)
          · exact ⟨rfl,(H).admitted_empty _⟩
          · refine ⟨hgrade,?_⟩
            have h := (H).admitted_limit hl (fun a ha => (hearlier a).mp (hm a ha)) hc
            exact (show (i,q.2) = q from Prod.ext hgrade.symm rfl) ▸ h
          · exact ⟨rfl,et.symm ▸ (H).admitted_tag ((hearlier a).mp hm).2 ha⟩
        · rintro ⟨hgrade,hq⟩
          rcases ((H).stage_iff i q.2).mp
            ((Prod.ext hgrade rfl : q = (i,q.2)) ▸ hq) with
            ⟨e,_⟩ | ⟨j,ej,_⟩ | ⟨a,ha,hm,et,ep⟩ | ⟨_,ep | ⟨hp,hc⟩⟩
          · exact (hz e).elim
          · exact (hs ⟨j,ej⟩).elim
          · exact Or.inr ⟨a,ha,(hearlier a).mpr hm,et,Prod.ext hgrade ep⟩
          · exact Or.inl (Or.inl (Prod.ext hgrade ep))
          · exact Or.inl (Or.inr ⟨⟨hgrade,fun a ha => (hearlier a).mpr (hp a ha)⟩,hc⟩)

theorem mem_allEarlier (i : I) (q : PotentialLabel I U) :
    C.mem q (B.earlierUnion i (fun j _ => B.levels S w j)) ↔ O.lt q.1 i ∧ (H).admitted q :=
  B.earlier_iff S w (fun j _ => B.levels_correct S w j)

noncomputable def codedStages : CodedStages H where
  levels := B.levels S w
  earlier i := B.earlierUnion i (fun j _ => B.levels S w j)
  mem_levels := B.levels_correct S w
  mem_earlier := B.mem_allEarlier S w

end StageSets
end Mereology
