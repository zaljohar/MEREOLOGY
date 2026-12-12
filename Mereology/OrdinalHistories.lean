import Mereology.StageSets

namespace Mereology

open OrdinalStages

universe u v
variable {I : Type u} {U : Type v} {O : OrdinalFrame I} {C : PayloadCodes I U O}

namespace OrdinalFrame

def Through (O : OrdinalFrame I) (j i : I) : Prop := j = i ∨ O.lt j i

theorem through_of_lt_through (O : OrdinalFrame I) {i j k : I}
    (h : O.lt i j) (h' : O.Through j k) : O.Through i k :=
  Or.inr (h'.elim (fun e => e ▸ h) (O.trans h))

theorem lt_of_through_lt (O : OrdinalFrame I) {i j k : I}
    (h : O.Through i j) (h' : O.lt j k) : O.lt i k :=
  h.elim (fun e => e.symm ▸ h') (fun h => O.trans h h')

end OrdinalFrame

/-- Graphs of initial histories are ambient sets of pairs consisting of a
grade and a stage code. The two image operations take the union of the
stage sets found in the specified portion of such a graph. -/
structure HistoryAlgebra (C : PayloadCodes I U O) extends StageSetAlgebra C where
  imageBefore : I → U → U
  mem_imageBefore : ∀ i h q, C.mem q (imageBefore i h) ↔
    ∃ j p, O.lt j i ∧ C.mem (j,p) h ∧ C.mem q p
  imageAt : I → U → U
  mem_imageAt : ∀ i h q, C.mem q (imageAt i h) ↔
    ∃ p, C.mem (i,p) h ∧ C.mem q p

namespace HistoryAlgebra

variable (A : HistoryAlgebra C) (S : PrivateStages U O)

/-- The next level is computed from a set-coded history. Only its
strictly earlier portion can affect the output at this grade. -/
noncomputable def output (i : I) (history : U) : U := by
  classical
  exact if i = O.zero then C.single C.root
    else if h : ∃ j, i = O.succ j then
      A.toStageSetAlgebra.tagged S i (A.imageBefore i history) (A.gradePower i (A.imageAt h.choose history))
    else A.toStageSetAlgebra.tagged S i (A.imageBefore i history)
      (A.insert (i,C.empty) (A.filterCofinal i (A.gradePower i (A.imageBefore i history))))

theorem output_congr {i : I} {h k : U}
    (agree : ∀ j, O.lt j i → ∀ p, C.mem (j,p) h ↔ C.mem (j,p) k) :
    A.output S i h = A.output S i k := by
  classical
  have images : A.imageBefore i h = A.imageBefore i k := by
    apply C.ext
    intro q
    rw [A.mem_imageBefore,A.mem_imageBefore]
    constructor <;> rintro ⟨j,p,hji,hp,hq⟩
    · exact ⟨j,p,hji,(agree j hji p).mp hp,hq⟩
    · exact ⟨j,p,hji,(agree j hji p).mpr hp,hq⟩
  unfold output
  split
  · rfl
  split
  · rename_i hs
    have iEq := hs.choose_spec
    have hji : O.lt hs.choose i :=
      Eq.mp (congrArg (O.lt hs.choose) iEq.symm) (O.lt_succ hs.choose)
    have e : A.imageAt hs.choose h = A.imageAt hs.choose k := by
      apply C.ext
      intro q
      rw [A.mem_imageAt,A.mem_imageAt]
      constructor <;> rintro ⟨p,hp,hq⟩
      · exact ⟨p,(agree _ hji p).mp hp,hq⟩
      · exact ⟨p,(agree _ hji p).mpr hp,hq⟩
    rw [images,e]
  · rw [images]

/-- A coherent history through grade i includes the level at i itself. -/
structure Good (i : I) (history : U) : Prop where
  within : ∀ q, C.mem q history → O.Through q.1 i
  total : ∀ j, O.Through j i → ∃ p, C.mem (j,p) history
  equation : ∀ j p, C.mem (j,p) history → p = A.output S j history

theorem mem_good_iff {i j : I} {h p : U} (hh : A.Good S i h) (hj : O.Through j i) :
    C.mem (j,p) h ↔ p = A.output S j h := by
  refine ⟨hh.equation j p,?_⟩
  intro e
  obtain ⟨p',hp⟩ := hh.total j hj
  exact ((hh.equation j p' hp).trans e.symm) ▸ hp

/-- The precise ordinal induction and set-replacement instances used for
recursion on represented histories. The least elements concern only the
displayed definable classes, and the join has a set-sized ordinal domain. -/
structure HistoryPrinciples where
  leastDisagreement : ∀ i j h k, A.Good S i h → A.Good S j k →
    (∃ l, O.Through l i ∧ O.Through l j ∧ A.output S l h ≠ A.output S l k) →
    ∃ l, O.Through l i ∧ O.Through l j ∧ A.output S l h ≠ A.output S l k ∧
      ∀ m, O.lt m l → A.output S m h = A.output S m k
  leastMissing :
    (∃ i, ¬ ∃ h, A.Good S i h) →
    ∃ i, (¬ ∃ h, A.Good S i h) ∧ ∀ j, O.lt j i → ∃ h, A.Good S j h
  mergeEarlier : ∀ i,
    (∀ j, O.lt j i → ∃! h, A.Good S j h) →
    ∃ prior : U, ∀ q, C.mem q prior ↔
      ∃ j, O.lt j i ∧ ∃ h, A.Good S j h ∧ C.mem q h

variable (P : A.HistoryPrinciples S)
include P

theorem histories_agree {i j l : I} {h k : U} (hh : A.Good S i h) (hk : A.Good S j k)
    (hli : O.Through l i) (hlj : O.Through l j) :
    A.output S l h = A.output S l k := by
  apply Classical.byContradiction
  intro hne
  obtain ⟨m,hmi,hmj,hm,hmin⟩ :=
    P.leastDisagreement i j h k hh hk ⟨l,hli,hlj,hne⟩
  apply hm
  apply A.output_congr S
  intro n hnm p
  rw [A.mem_good_iff S hh (O.through_of_lt_through hnm hmi),
    A.mem_good_iff S hk (O.through_of_lt_through hnm hmj), hmin n hnm]

theorem history_unique {i : I} {h k : U} (hh : A.Good S i h) (hk : A.Good S i k) : h = k := by
  apply C.ext
  rintro ⟨j,p⟩
  constructor
  · intro hp
    have hj := hh.within (j,p) hp
    exact (A.mem_good_iff S hk hj).mpr ((hh.equation j p hp).trans
      (A.histories_agree S P hh hk hj hj))
  · intro hp
    have hj := hk.within (j,p) hp
    exact (A.mem_good_iff S hh hj).mpr ((hk.equation j p hp).trans
      (A.histories_agree S P hk hh hj hj))

/-- Recursion by set-coded initial histories and class replacement. -/
theorem history_exists (i : I) : ∃! h, A.Good S i h := by
  classical
  have all : ∀ i, ∃ h, A.Good S i h := by
    intro i
    apply Classical.byContradiction
    intro hi
    obtain ⟨l,hl,hprior⟩ := P.leastMissing ⟨i,hi⟩
    have hUnique (j : I) (hj : O.lt j l) : ∃! h, A.Good S j h := by
      obtain ⟨h,hh⟩ := hprior j hj
      exact ⟨h,hh,fun k hk => A.history_unique S P hk hh⟩
    obtain ⟨prior,hp⟩ := P.mergeEarlier l hUnique
    let out := A.output S l prior
    let new := A.insert (l,out) prior
    have prefixScope (q : PotentialLabel I U) (hq : C.mem q prior) : O.lt q.1 l := by
      obtain ⟨j,hjl,h,hh,hr⟩ := (hp q).mp hq
      exact O.lt_of_through_lt (hh.within q hr) hjl
    have prefixAgrees (j : I) (h : U) (hjl : O.lt j l) (hh : A.Good S j h)
        (k : I) (hkj : O.Through k j) (p : U) :
        C.mem (k,p) prior ↔ C.mem (k,p) h := by
      constructor
      · intro hz
        obtain ⟨m,_,g,hg,hp'⟩ := (hp (k,p)).mp hz
        have hkm := hg.within (k,p) hp'
        exact (A.mem_good_iff S hh hkj).mpr ((hg.equation k p hp').trans
          (A.histories_agree S P hg hh hkm hkj))
      · exact fun hq => (hp (k,p)).mpr ⟨j,hjl,h,hh,hq⟩
    have beforeTop (j : I) (hjl : O.lt j l) (p : U) :
        C.mem (j,p) new ↔ C.mem (j,p) prior := by
      change C.mem (j,p) (A.insert (l,out) prior) ↔ _
      rw [A.mem_insert]
      refine ⟨fun h => h.resolve_left ?_,Or.inr⟩
      intro e
      have ej : j = l := congrArg Prod.fst e
      exact O.irrefl l (ej ▸ hjl)
    refine hl ⟨new,⟨?_,?_,?_⟩⟩
    · intro q hq
      change C.mem q (A.insert (l,out) prior) at hq
      rcases (A.mem_insert q _ _).mp hq with rfl | hq
      · exact Or.inl rfl
      · exact Or.inr (prefixScope q hq)
    · intro j hj
      rcases hj with rfl | hj
      · exact ⟨out,(A.mem_insert _ _ _).mpr (Or.inl rfl)⟩
      · obtain ⟨h,hh⟩ := hprior j hj
        obtain ⟨p,hp'⟩ := hh.total j (Or.inl rfl)
        exact ⟨p,(beforeTop j hj p).mpr ((prefixAgrees j h hj hh j (Or.inl rfl) p).mpr hp')⟩
    · intro j p hjp
      change C.mem (j,p) (A.insert (l,out) prior) at hjp
      rcases (A.mem_insert (j,p) _ _).mp hjp with e | hm
      · have ej : j = l := congrArg Prod.fst e
        have ep : p = out := congrArg Prod.snd e
        subst j
        exact ep.trans (A.output_congr S (fun k hk p => (beforeTop k hk p).symm))
      · obtain ⟨k,hkl,h,hh,hq⟩ := (hp (j,p)).mp hm
        have hjk := hh.within (j,p) hq
        refine (hh.equation j p hq).trans (A.output_congr S ?_)
        intro n hnj b
        have hnk := O.through_of_lt_through hnj hjk
        have hnl := O.lt_of_through_lt hnk hkl
        exact ((prefixAgrees k h hkl hh n hnk b).symm).trans (beforeTop n hnl b).symm
  obtain ⟨h,hh⟩ := all i
  exact ⟨h,hh,fun k hk => A.history_unique S P hk hh⟩

noncomputable def historyAt (i : I) : U :=
  Classical.choose (A.history_exists S P i)

theorem historyAt_good (i : I) : A.Good S i (A.historyAt S P i) :=
  (Classical.choose_spec (A.history_exists S P i)).1

noncomputable def levels (i : I) : U := A.output S i (A.historyAt S P i)

theorem historyAt_mem {i j : I} {p : U} (hj : O.Through j i) :
    C.mem (j,p) (A.historyAt S P i) ↔ p = A.levels S P j := by
  rw [A.mem_good_iff S (A.historyAt_good S P i) hj]
  rw [A.histories_agree S P (A.historyAt_good S P i)
    (A.historyAt_good S P j) hj (Or.inl rfl)]
  rfl

omit P in
theorem output_grade {i : I} {h : U} {q : PotentialLabel I U}
    (hq : C.mem q (A.output S i h)) : q.1 = i := by
  classical
  unfold output at hq
  split at hq
  · rename_i e
    exact (congrArg Prod.fst ((C.mem_single q C.root).mp hq)).trans e.symm
  · split at hq
    · rcases (A.toStageSetAlgebra.mem_tagged S).mp hq with hb | ⟨_,_,_,_,e⟩
      · exact (A.mem_gradePower _ _ q).mp hb |>.1
      · exact congrArg Prod.fst e
    · rcases (A.toStageSetAlgebra.mem_tagged S).mp hq with hb | ⟨_,_,_,_,e⟩
      · rcases (A.mem_insert _ _ _).mp hb with e | hc
        · exact congrArg Prod.fst e
        · exact (A.mem_gradePower _ _ q).mp ((A.mem_filterCofinal _ _ _).mp hc).1 |>.1
      · exact congrArg Prod.fst e

private theorem imageAt_correct {i j : I} (hj : O.Through j i) (q : PotentialLabel I U) :
    C.mem q (A.imageAt j (A.historyAt S P i)) ↔ C.mem q (A.levels S P j) := by
  rw [A.mem_imageAt]
  constructor
  · rintro ⟨p,hp,hq⟩
    exact ((A.historyAt_mem S P hj).mp hp) ▸ hq
  · intro hq
    exact ⟨_,(A.historyAt_mem S P hj).mpr rfl,hq⟩

theorem imageBefore_correct (i : I) (q : PotentialLabel I U) :
    C.mem q (A.imageBefore i (A.historyAt S P i)) ↔
      O.lt q.1 i ∧ C.mem q (A.levels S P q.1) := by
  rw [A.mem_imageBefore]
  constructor
  · rintro ⟨j,p,hji,hp,hq⟩
    have h := (A.historyAt_mem S P (Or.inr hji)).mp hp
    have hq' := h ▸ hq
    have e : q.1 = j := A.output_grade S hq'
    exact ⟨e.symm ▸ hji,e.symm ▸ hq'⟩
  · rintro ⟨hq,hp⟩
    exact ⟨q.1,_,hq,(A.historyAt_mem S P (Or.inr hq)).mpr rfl,hp⟩

omit P in
private theorem output_rule (i : I) (p h : U) (live : PotentialLabel I U → Prop)
    (before : ∀ q, C.mem q (A.imageBefore i h) ↔ O.lt q.1 i ∧ live q)
    (atLevel : ∀ j, O.lt j i → ∀ q, C.mem q (A.imageAt j h) ↔ q.1 = j ∧ live q) :
    C.mem (i,p) (A.output S i h) ↔
      Rule C S (fun q => O.lt q.1 i ∧ live q) i p := by
  classical
  unfold output
  split
  · rename_i e
    subst i
    rw [C.mem_single]
    constructor
    · intro h
      exact Or.inl ⟨rfl,congrArg Prod.snd h⟩
    · rintro (⟨_,e⟩ | ⟨j,e,_⟩ | ⟨q,_,hq,_,_⟩ | ⟨hl,_⟩)
      · exact Prod.ext rfl e
      · exact (O.succ_ne_zero j e.symm).elim
      · exact (O.zero_least q.1 hq.1).elim
      · exact (O.limit_not_zero hl rfl).elim
  · rename_i hz
    split
    · rename_i hs
      let j := hs.choose
      have ej : i = O.succ j := hs.choose_spec
      have hji : O.lt j i := ej.symm ▸ O.lt_succ j
      rw [A.toStageSetAlgebra.mem_tagged,A.mem_gradePower]
      constructor
      · rintro (⟨_,hm⟩ | ⟨q,hq,hb,et,eq⟩)
        · refine Or.inr (Or.inl ⟨j,ej,?_⟩)
          intro q hq
          obtain ⟨e,h⟩ := (atLevel j hji q).mp (hm q hq)
          exact ⟨e,e.symm ▸ hji,h⟩
        · exact Or.inr (Or.inr (Or.inl ⟨q,hq,(before q).mp hb,et,congrArg Prod.snd eq⟩))
      · rintro (⟨e,_⟩ | ⟨k,ek,h⟩ | ⟨q,hq,hb,et,ep⟩ | ⟨hl,_⟩)
        · exact (hz e).elim
        · have ee := O.succ_injective (ek.symm.trans ej)
          refine Or.inl ⟨rfl,fun q hq' => (atLevel j hji q).mpr ?_⟩
          exact ⟨(h q hq').1.trans ee,(h q hq').2.2⟩
        · exact Or.inr ⟨q,hq,(before q).mpr hb,et,Prod.ext rfl ep⟩
        · exact (O.succ_not_limit j (ej ▸ hl)).elim
    · rename_i hs
      have hl : O.IsLimit i := ((O.zero_or_succ_or_limit i).resolve_left hz).resolve_left hs
      rw [A.toStageSetAlgebra.mem_tagged,A.mem_insert,A.mem_filterCofinal,A.mem_gradePower]
      constructor
      · rintro ((ep | ⟨⟨_,hm⟩,hc⟩) | ⟨q,hq,hb,et,eq⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨hl,Or.inl (congrArg Prod.snd ep)⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hl,Or.inr ⟨fun q hq => (before q).mp (hm q hq),hc⟩⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨q,hq,(before q).mp hb,et,congrArg Prod.snd eq⟩))
      · rintro (⟨e,_⟩ | ⟨j,e,_⟩ | ⟨q,hq,hb,et,ep⟩ | ⟨_,ep | ⟨hm,hc⟩⟩)
        · exact (hz e).elim
        · exact (hs ⟨j,e⟩).elim
        · exact Or.inr ⟨q,hq,(before q).mpr hb,et,Prod.ext rfl ep⟩
        · exact Or.inl (Or.inl (Prod.ext rfl ep))
        · exact Or.inl (Or.inr ⟨⟨rfl,fun q hq => (before q).mpr (hm q hq)⟩,hc⟩)

/-- The represented-history proof supplies the defining equation of the
ordinal hierarchy. It does not use an external well-foundedness proof. -/
noncomputable def hierarchy : Hierarchy C S where
  admitted q := C.mem q (A.levels S P q.1)
  equation := by
    rintro ⟨i,p⟩
    apply A.output_rule S
    · exact A.imageBefore_correct S P i
    · intro j hj q
      rw [A.imageAt_correct S P (Or.inr hj)]
      exact ⟨fun h => let e := A.output_grade S h; ⟨e,e.symm ▸ h⟩,
        fun ⟨e,h⟩ => e ▸ h⟩

noncomputable def codedStages : CodedStages (A.hierarchy S P) where
  levels := A.levels S P
  earlier i := A.imageBefore i (A.historyAt S P i)
  mem_levels i q := by
    change C.mem q (A.levels S P i) ↔ q.1 = i ∧ C.mem q (A.levels S P q.1)
    exact ⟨fun h => let e := A.output_grade S h; ⟨e,e.symm ▸ h⟩,fun ⟨e,h⟩ => e ▸ h⟩
  mem_earlier := A.imageBefore_correct S P

end HistoryAlgebra
end Mereology
