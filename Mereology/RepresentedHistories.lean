import Mereology.AmbientPairs

namespace Mereology
open OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable (S : RepresentedTags T E)

set_option quotPrecheck false

local notation "O" => T.ordinalFrame
local notation "C" => (E.historyEncoding T).payloadCodes T
local notation "A" => (E.historyEncoding T).historyAlgebra T
local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4
local notation "v6" => Variable.succ v5
local notation "v7" => Variable.succ v6

namespace RepresentedHistories

noncomputable section

private def mem (a b : Variable .set Γ) : ClassTemplate N Γ := .atom (.setMem a b)
private def eq (a b : Variable .set Γ) : ClassTemplate N Γ := .atom (.setEq a b)
private def empty (a : Variable .set Γ) : ClassTemplate N Γ := .atom (.emptySpec a)
private def succ (a b : Variable .set Γ) : ClassTemplate N Γ := .atom (.successorSpec a b)
private def ord (a : Variable .set Γ) : ClassTemplate N Γ := .atom (.ordinalSpec a)

@[simp] private theorem holds_mem (a b : Variable .set Γ) (v : N.Valuation Γ) :
    (mem a b).holds v ↔ N.mem (v .set a) (v .set b) := ClassTemplate.holds_atom ..
@[simp] private theorem holds_eq (a b : Variable .set Γ) (v : N.Valuation Γ) :
    (eq a b).holds v ↔ v .set a = v .set b := ClassTemplate.holds_atom ..
@[simp] private theorem holds_empty (a : Variable .set Γ) (v : N.Valuation Γ) :
    (empty a).holds v ↔ N.EmptySet (v .set a) := ClassTemplate.holds_atom ..
@[simp] private theorem holds_succ (a b : Variable .set Γ) (v : N.Valuation Γ) :
    (succ a b).holds v ↔ N.SuccessorSet (v .set a) (v .set b) := ClassTemplate.holds_atom ..
@[simp] private theorem holds_ord (a : Variable .set Γ) (v : N.Valuation Γ) :
    (ord a).holds v ↔ N.OrdinalSet (v .set a) :=
  (ClassTemplate.holds_atom ..).trans (ClassFormula.holds_ordinalSpec ..)

attribute [local simp] TwoSortedModel.Valuation.push TwoSortedModel.domain
  ClassTemplate.val1 ClassTemplate.val2 ClassTemplate.val3 ClassTemplate.val4

private def hasLevel : ClassTemplate N [.set,.set,.set] :=
  (((E.graph.at3 v2 v1 v0).conj (mem v0 v3)).conj (mem v4 v1)).ex .set |>.ex .set

private theorem hasLevel_correct (i : N.Ordinal) (h x : U) :
    (hasLevel E).holds (ClassTemplate.val3 N (s := .set) (t := .set) (k := .set) i.val h x) ↔
      N.mem x ((A).imageAt i h) := by
  obtain ⟨q,rfl⟩ := E.surjective x
  change _ ↔ (C).mem q ((A).imageAt i h)
  rw [(A).mem_imageAt]
  simp only [hasLevel,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    E.graph_at,holds_mem,ClassTemplate.val3,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨p,_,⟨⟨j,e,rfl⟩,hh⟩,hp⟩
    exact ⟨p,(Subtype.ext e : i = j).symm ▸ hh,hp⟩
  · exact fun ⟨p,hh,hp⟩ => ⟨p,E.encode (i,p),⟨⟨i,rfl,rfl⟩,hh⟩,hp⟩

private def earlier : ClassTemplate N [.set,.set,.set] :=
  ((mem v0 v1).conj ((hasLevel E).at3 v0 v2 v3)).ex .set

private theorem earlier_correct (i : N.Ordinal) (h x : U) :
    (earlier E).holds (ClassTemplate.val3 N (s := .set) (t := .set) (k := .set) i.val h x) ↔
      N.mem x ((A).imageBefore i h) := by
  obtain ⟨q,rfl⟩ := E.surjective x
  change _ ↔ (C).mem q ((A).imageBefore i h)
  rw [(A).mem_imageBefore]
  simp only [earlier,ClassTemplate.holds_ex,ClassTemplate.holds_conj,holds_mem,
    ClassTemplate.holds_at3,ClassTemplate.val3,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨j,hji,hj⟩
    let k : N.Ordinal := ⟨j,T.ordinal_member i.property hji⟩
    have hm : (C).mem q ((A).imageAt k h) := (hasLevel_correct T E k h _).mp hj
    obtain ⟨p,hp,hq⟩ := ((A).mem_imageAt k h q).mp hm
    exact ⟨k,p,hji,hp,hq⟩
  · rintro ⟨j,p,hji,hp,hq⟩
    exact ⟨j.val,hji,(hasLevel_correct T E j h _).mpr (((A).mem_imageAt j h q).mpr ⟨p,hp,hq⟩)⟩

private def previous (j i : Variable .set Γ) : ClassTemplate N Γ :=
  (ord j).conj (succ j i)

private def hasPrevious : ClassTemplate N [.set] := (previous v0 v1).ex .set

@[simp] private theorem zero_correct (i : N.Ordinal) :
    N.EmptySet i.val ↔ i = (O).zero :=
  ⟨fun h => Subtype.ext (T.emptySet_unique h T.ordinalZero_empty),
    fun e => e.symm ▸ T.ordinalZero_empty⟩

@[simp] private theorem previous_correct (j i : N.Ordinal) :
    N.SuccessorSet j.val i.val ↔ i = (O).succ j :=
  ⟨fun h => Subtype.ext (T.successorSet_unique h (T.ordinalSucc_spec j)),
    fun e => e.symm ▸ T.ordinalSucc_spec j⟩

private theorem hasPrevious_correct (i : N.Ordinal) :
    (hasPrevious (N := N)).holds (ClassTemplate.val1 N (s := .set) i.val) ↔
      ∃ j, i = (O).succ j := by
  simp only [hasPrevious,previous,ClassTemplate.holds_ex,ClassTemplate.holds_conj,holds_ord,
    holds_succ,ClassTemplate.val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact ⟨fun ⟨j,ho,h⟩ => ⟨⟨j,ho⟩,(previous_correct T ⟨j,ho⟩ i).mp h⟩,
    fun ⟨j,e⟩ => ⟨j.val,j.property,(previous_correct T j i).mpr e⟩⟩

private def rootPair : ClassTemplate N [.set,.set] :=
  ((mem v0 v2).iff ((eq v0 v1).disj (eq v0 v3))).all .set |>.fix (s := .set) (E.encode (C).root)

private theorem rootPair_correct (p : U) (q : N.Ordinal × U) :
    (rootPair T E).holds (ClassTemplate.val2 N (s := .set) (t := .set) p (E.encode q)) ↔
      p = (C).pair (C).root q := by
  simp only [rootPair,ClassTemplate.holds_fix,ClassTemplate.holds_all,
    ClassTemplate.holds_iff,holds_mem,ClassTemplate.holds_disj,holds_eq,
    ClassTemplate.val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · intro h
    apply (C).ext
    intro r
    rw [(C).mem_pair]
    exact (h (E.encode r)).trans (or_congr ⟨E.injective,congrArg E.encode⟩
      ⟨E.injective,congrArg E.encode⟩)
  · rintro rfl x
    obtain ⟨r,rfl⟩ := E.surjective x
    exact ((C).mem_pair r (C).root q).trans (or_congr
      ⟨congrArg E.encode,E.injective⟩ ⟨congrArg E.encode,E.injective⟩)

private def highCode : ClassTemplate N [.set] :=
  (((E.graph.at3 v1 v0 v3).conj (mem v2 v1)).ex .set |>.ex .set).fix
    (s := .set) ((O).succ (O).zero).val

@[simp] private theorem highCode_correct (q : N.Ordinal × U) :
    (highCode T E).holds (ClassTemplate.val1 N (s := .set) (E.encode q)) ↔
      (O).lt ((O).succ (O).zero) q.1 := by
  simp only [highCode,ClassTemplate.holds_fix,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    E.graph_at,holds_mem,ClassTemplate.val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact ⟨fun ⟨_,_,⟨j,rfl,e⟩,h⟩ => (congrArg Prod.fst (E.injective e)).symm ▸ h,
    fun h => ⟨q.1.val,q.2,⟨q.1,rfl,rfl⟩,h⟩⟩

private def eligibleCode : ClassTemplate N [.set] :=
  if S.scheme.enabled then highCode T E else .atom .falsum

@[simp] private theorem eligibleCode_correct (q : N.Ordinal × U) :
    (eligibleCode T E S).holds (ClassTemplate.val1 N (s := .set) (E.encode q)) ↔
      S.scheme.Eligible q := by
  unfold eligibleCode PrivateStages.Eligible
  split
  · rename_i h
    rw [highCode_correct]
    exact ⟨fun hq => ⟨h,hq⟩,And.right⟩
  · rename_i h
    exact ⟨False.elim,fun hh => (h hh.1).elim⟩

private def privatePayload : ClassTemplate N [.set,.set,.set] :=
  (((eligibleCode T E S).at1 v0).conj (((earlier E).at3 v1 v2 v0).conj
    ((S.graph.at2 v0 v1).conj ((rootPair T E).at2 v3 v0)))).ex .set

private theorem privatePayload_correct (i : N.Ordinal) (h p : U) :
    (privatePayload T E S).holds (ClassTemplate.val3 N (s := .set) (t := .set) (k := .set) i.val h p) ↔
      ∃ q, S.scheme.Eligible q ∧ (C).mem q ((A).imageBefore i h) ∧
        i = S.scheme.tag q ∧ p = (C).pair (C).root q := by
  simp only [privatePayload,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    ClassTemplate.holds_at1,ClassTemplate.holds_at2,ClassTemplate.holds_at3,
    ClassTemplate.val3,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨z,hz,hb,ht,hp⟩
    obtain ⟨q,rfl⟩ := E.surjective z
    obtain ⟨r,er,ei⟩ := (S.graph_correct _ _).mp ht
    exact ⟨q,(eligibleCode_correct T E S q).mp hz,(earlier_correct T E i h _).mp hb,
      (E.injective er).symm ▸ Subtype.ext ei,(rootPair_correct T E p q).mp hp⟩
  · rintro ⟨q,hq,hb,hi,hp⟩
    exact ⟨E.encode q,(eligibleCode_correct T E S q).mpr hq,(earlier_correct T E i h _).mpr hb,
      (S.graph_correct _ _).mpr ⟨q,rfl,congrArg Subtype.val hi⟩,
      (rootPair_correct T E p q).mpr hp⟩

private def successorPayload : ClassTemplate N [.set,.set,.set] :=
  (((previous v0 v1).conj
    (((mem v0 v4).imp ((hasLevel E).at3 v1 v3 v0)).all .set))).ex .set

private theorem successorPayload_correct (i : N.Ordinal) (h p : U) :
    (successorPayload E).holds (ClassTemplate.val3 N (s := .set) (t := .set) (k := .set) i.val h p) ↔
      ∃ j, i = (O).succ j ∧ ∀ r, (C).mem r p → (C).mem r ((A).imageAt j h) := by
  simp only [successorPayload,previous,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    holds_ord,holds_succ,ClassTemplate.holds_all,ClassTemplate.holds_imp,
    holds_mem,ClassTemplate.holds_at3,ClassTemplate.val3,TwoSortedModel.Valuation.push,
    TwoSortedModel.domain]
  constructor
  · rintro ⟨j,⟨hj,hs⟩,hr⟩
    let k : N.Ordinal := ⟨j,hj⟩
    exact ⟨k,(previous_correct T k i).mp hs,
      fun r hm => (hasLevel_correct T E k h (E.encode r)).mp (hr _ hm)⟩
  · rintro ⟨j,e,hr⟩
    refine ⟨j.val,⟨j.property,(previous_correct T j i).mpr e⟩,?_⟩
    intro z hm
    obtain ⟨r,rfl⟩ := E.surjective z
    exact (hasLevel_correct T E j h (E.encode r)).mpr (hr r hm)

private def limitPayload : ClassTemplate N [.set,.set,.set,.set] :=
  ((hasPrevious (N := N)).at1 v0).neg.conj
    ((empty v2).disj
      ((((mem v0 v3).imp ((earlier E).at3 v1 v2 v0)).all .set).conj
        (E.cofinalGraph.at2 v0 v3)))

private theorem emptyPayload_correct (p : U) : N.EmptySet p ↔ p = (C).empty := by
  have he : N.EmptySet (C).empty := by
    intro z
    obtain ⟨q,rfl⟩ := E.surjective z
    exact (C).mem_empty q
  exact ⟨fun h => T.emptySet_unique h he,fun e => e.symm ▸ he⟩

private theorem limitPayload_correct (i : N.Ordinal) (h : U) (q : N.Ordinal × U) :
    (limitPayload E).holds (ClassTemplate.val4 N (s := .set) (t := .set)
      (k := .set) (l := .set) i.val h q.2 (E.encode q)) ↔
      (¬ ∃ j, i = (O).succ j) ∧ (q.2 = (C).empty ∨
        (∀ r, (C).mem r q.2 → (C).mem r ((A).imageBefore i h)) ∧ (C).StrictlyCofinal q.2 i) := by
  simp only [limitPayload,ClassTemplate.holds_conj,ClassTemplate.holds_neg,ClassTemplate.holds_at1,
    ClassTemplate.holds_disj,holds_empty,ClassTemplate.holds_all,ClassTemplate.holds_imp,
    holds_mem,ClassTemplate.holds_at3,ClassTemplate.holds_at2,ClassTemplate.val4,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  refine and_congr (not_congr (hasPrevious_correct T i)) (or_congr
    (emptyPayload_correct T E q.2) (and_congr ?_ (E.cofinalGraph_correct T i q)))
  refine ⟨fun f r hr => (earlier_correct T E i h _).mp (f _ hr),?_⟩
  intro f z hz
  obtain ⟨r,rfl⟩ := E.surjective z
  exact (earlier_correct T E i h _).mpr (f r hz)

private def nonzeroPayload : ClassTemplate N [.set,.set,.set,.set] :=
  ((successorPayload E).at3 v0 v1 v2).disj
    ((limitPayload E).disj ((privatePayload T E S).at3 v0 v1 v2))

private theorem nonzeroPayload_correct (i : N.Ordinal) (h : U) (q : N.Ordinal × U) :
    (nonzeroPayload T E S).holds
      (ClassTemplate.val4 N (s := .set) (t := .set) (k := .set) (l := .set)
        i.val h q.2 (E.encode q)) ↔
      (∃ j, i = (O).succ j ∧ ∀ r, (C).mem r q.2 → (C).mem r ((A).imageAt j h)) ∨
      ((¬ ∃ j, i = (O).succ j) ∧ (q.2 = (C).empty ∨
        (∀ r, (C).mem r q.2 → (C).mem r ((A).imageBefore i h)) ∧
          (C).StrictlyCofinal q.2 i)) ∨
      (∃ r, S.scheme.Eligible r ∧ (C).mem r ((A).imageBefore i h) ∧
        i = S.scheme.tag r ∧ q.2 = (C).pair (C).root r) := by
  simp only [nonzeroPayload,ClassTemplate.holds_disj,ClassTemplate.holds_at3,
    ClassTemplate.val4,TwoSortedModel.Valuation.push]
  exact or_congr (successorPayload_correct T E i h q.2)
    (or_congr (limitPayload_correct T E i h q) (privatePayload_correct T E S i h q.2))

/-- Membership in the next stage, evaluated on any candidate history. -/
private def outputMember : ClassTemplate N [.set,.set,.set] :=
  (((E.graph.at3 v1 v0 v3).conj (((empty v1).conj (empty v0)).disj
    ((empty v1).neg.conj ((nonzeroPayload T E S).at4 v1 v2 v0 v3))))).ex .set

private theorem outputMember_correct (i : N.Ordinal) (h x : U) :
    (outputMember T E S).holds (ClassTemplate.val3 N (s := .set) (t := .set) (k := .set) i.val h x) ↔
      N.mem x ((A).output S.scheme i h) := by
  obtain ⟨q,rfl⟩ := E.surjective x
  change _ ↔ (C).mem q ((A).output S.scheme i h)
  simp only [outputMember,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_disj,
    ClassTemplate.holds_neg,E.graph_at,holds_empty,ClassTemplate.holds_at4,
    ClassTemplate.val3,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  have eliminatePayload :
      (∃ p, (∃ j : N.Ordinal, i.val = j.val ∧ E.encode q = E.encode (j,p)) ∧
        ((N.EmptySet i.val ∧ N.EmptySet p) ∨
          ¬ N.EmptySet i.val ∧ (nonzeroPayload T E S).holds
            (ClassTemplate.val4 N (s := .set) (t := .set) (k := .set) (l := .set)
              i.val h p (E.encode q)))) ↔
      q.1 = i ∧
        ((N.EmptySet i.val ∧ N.EmptySet q.2) ∨
          ¬ N.EmptySet i.val ∧ (nonzeroPayload T E S).holds
            (ClassTemplate.val4 N (s := .set) (t := .set) (k := .set) (l := .set)
              i.val h q.2 (E.encode q))) := by
    constructor
    · rintro ⟨p,⟨j,e,eq⟩,hp⟩
      have e' := E.injective eq
      exact ⟨(congrArg Prod.fst e').trans (Subtype.ext e.symm),
        (congrArg Prod.snd e').symm ▸ hp⟩
    · intro ⟨e,hp⟩
      exact ⟨q.2,⟨i,rfl,congrArg E.encode (Prod.ext e rfl)⟩,hp⟩
  refine eliminatePayload.trans ?_
  rw [zero_correct T,emptyPayload_correct T E,nonzeroPayload_correct T E S]
  unfold HistoryAlgebra.output
  split
  · rename_i e
    subst i
    rw [(C).mem_single]
    constructor
    · rintro ⟨hg,h⟩
      exact Prod.ext hg ((h.resolve_right (fun h' => h'.1 rfl)).2)
    · intro h'
      exact ⟨congrArg Prod.fst h',Or.inl ⟨rfl,congrArg Prod.snd h'⟩⟩
  · rename_i e
    simp only [e,false_and,not_false_eq_true,true_and,false_or]
    split
    · rename_i hs
      rw [(A).toStageSetAlgebra.mem_tagged,(A).mem_gradePower]
      constructor
      · rintro ⟨hg,⟨j,hj,hp⟩ | ⟨hn,_⟩ | ⟨r,hr,hm,ht,hp⟩⟩
        · have ej := (O).succ_injective (hj.symm.trans hs.choose_spec)
          exact Or.inl ⟨hg,ej ▸ hp⟩
        · exact (hn hs).elim
        · exact Or.inr ⟨r,hr,hm,ht,Prod.ext hg hp⟩
      · rintro (⟨hg,hp⟩ | ⟨r,hr,hm,ht,he⟩)
        · exact ⟨hg,Or.inl ⟨hs.choose,hs.choose_spec,hp⟩⟩
        · exact ⟨congrArg Prod.fst he,Or.inr (Or.inr
            ⟨r,hr,hm,ht,congrArg Prod.snd he⟩)⟩
    · rename_i hs
      simp only [hs,not_false_eq_true,true_and]
      rw [(A).toStageSetAlgebra.mem_tagged,(A).mem_insert,(A).mem_filterCofinal,(A).mem_gradePower]
      constructor
      · rintro ⟨hg,⟨j,hj,_⟩ | (hp | ⟨ha,hc⟩) | ⟨r,hr,hm,ht,hp⟩⟩
        · exact (hs ⟨j,hj⟩).elim
        · exact Or.inl (Or.inl (Prod.ext hg hp))
        · exact Or.inl (Or.inr ⟨⟨hg,ha⟩,hc⟩)
        · exact Or.inr ⟨r,hr,hm,ht,Prod.ext hg hp⟩
      · rintro ((he | ⟨⟨hg,ha⟩,hc⟩) | ⟨r,hr,hm,ht,he⟩)
        · exact ⟨congrArg Prod.fst he,Or.inr (Or.inl (Or.inl (congrArg Prod.snd he)))⟩
        · exact ⟨hg,Or.inr (Or.inl (Or.inr ⟨ha,hc⟩))⟩
        · exact ⟨congrArg Prod.fst he,Or.inr (Or.inr
            ⟨r,hr,hm,ht,congrArg Prod.snd he⟩)⟩

private def through (j i : Variable .set Γ) : ClassTemplate N Γ :=
  (ord j).conj ((eq j i).disj (mem j i))

private def nextLevel : ClassTemplate N [.set,.set,.set] :=
  ((mem v0 v3).iff ((outputMember T E S).at3 v1 v2 v0)).all .set

private theorem nextLevel_correct (i : N.Ordinal) (h p : U) :
    (nextLevel T E S).holds (ClassTemplate.val3 N (s := .set) (t := .set) (k := .set) i.val h p) ↔
      p = (A).output S.scheme i h := by
  simp only [nextLevel,ClassTemplate.holds_all,ClassTemplate.holds_iff,
    holds_mem,ClassTemplate.holds_at3,ClassTemplate.val3,TwoSortedModel.Valuation.push,
    TwoSortedModel.domain]
  exact ⟨fun hs => T.extensionality _ _ fun z => (hs z).trans (outputMember_correct T E S i h z),
    fun e z => by rw [e]; exact (outputMember_correct T E S i h z).symm⟩

private def historyWithin : ClassTemplate N [.set,.set] :=
  ((mem v0 v2).imp (((through v1 v3).conj (E.graph.at3 v1 v0 v2)).ex .set
    |>.ex .set)).all .set

private def historyTotal : ClassTemplate N [.set,.set] :=
  ((through v0 v1).imp (((E.graph.at3 v2 v1 v0).conj (mem v0 v4)).ex .set
    |>.ex .set)).all .set

private def historyEquation : ClassTemplate N [.set,.set] :=
  (((E.graph.at3 v2 v1 v0).conj (mem v0 v4)).imp
    ((nextLevel T E S).at3 v2 v4 v1)).all .set |>.all .set |>.all .set

private def good : ClassTemplate N [.set,.set] :=
  (historyWithin E).conj ((historyTotal E).conj (historyEquation T E S))

private theorem good_correct (i : N.Ordinal) (h : U) :
    (good T E S).holds (ClassTemplate.val2 N (s := .set) (t := .set) i.val h) ↔
      (A).Good S.scheme i h := by
  simp only [good,historyWithin,historyTotal,historyEquation,through,
    ClassTemplate.holds_ex,ClassTemplate.holds_all,ClassTemplate.holds_imp,
    ClassTemplate.holds_conj,ClassTemplate.holds_disj,ClassTemplate.holds_at3,
    holds_mem,holds_eq,holds_ord,E.graph_at,ClassTemplate.val2,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨within,total,equation⟩
    constructor
    · intro q hq
      obtain ⟨j,p,⟨_,hb⟩,k,rfl,he⟩ := within (E.encode q) hq
      have hgrade := congrArg Prod.fst (E.injective he)
      exact hgrade.symm ▸ hb.imp Subtype.ext id
    · intro j hj
      obtain ⟨p,z,⟨k,e,rfl⟩,hz⟩ := total j.val ⟨j.property,hj.imp (congrArg Subtype.val) id⟩
      exact ⟨p,(Subtype.ext e : j = k).symm ▸ hz⟩
    · intro j p hp
      exact (nextLevel_correct T E S j h p).mp
        (equation j.val p (E.encode (j,p)) ⟨⟨j,rfl,rfl⟩,hp⟩)
  · intro hg
    refine ⟨?_,?_,?_⟩
    · intro z hz
      obtain ⟨q,rfl⟩ := E.surjective z
      exact ⟨q.1.val,q.2,⟨q.1.property,(hg.within q hz).imp (congrArg Subtype.val) id⟩,
        q.1,rfl,rfl⟩
    · rintro j ⟨hj,hb⟩
      let k : N.Ordinal := ⟨j,hj⟩
      have hki : (O).Through k i := hb.imp Subtype.ext id
      obtain ⟨p,hp⟩ := hg.total k hki
      exact ⟨p,E.encode (k,p),⟨k,rfl,rfl⟩,hp⟩
    · rintro _ p _ ⟨⟨j,rfl,rfl⟩,hp⟩
      exact (nextLevel_correct T E S j h p).mpr (hg.equation j p hp)

private def disagreement : ClassTemplate N [.set,.set,.set,.set,.set] :=
  ((through v4 v0).conj (through v4 v1)).conj
    ((((outputMember T E S).at3 v5 v3 v0).iff
      ((outputMember T E S).at3 v5 v4 v0)).all .set).neg

private def goodPair : ClassTemplate N [.set] :=
  (((ClassTemplate.atom (TwoSortedSetAxioms.orderedPairSpec v2 v1 v0)).conj
    ((ord v1).conj ((good T E S).at2 v1 v0))).ex .set).ex .set

/-- The three represented history classes follow from actual instances
of impredicative comprehension, using only the two coding graphs. -/
theorem classRepresentations :
    ((E.historyEncoding T).historyAlgebra T).ClassRepresentations S.scheme T.ordinalPresentation where
  missing := by
    let f : ClassTemplate N [.set] := (((good T E S).at2 v1 v0).ex .set).neg
    obtain ⟨c,hc⟩ := ClassTemplate.comprehension T f
    refine ⟨c,fun i => (hc i.val).trans ?_⟩
    simp only [f,ClassTemplate.holds_neg,ClassTemplate.holds_ex,ClassTemplate.holds_at2,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    exact not_congr (exists_congr (good_correct T E S i))
  disagreement := by
    intro i j h k
    let f := ((((disagreement T E S).fix (s := .set) i.val).fix
      (s := .set) j.val).fix (s := .set) h).fix (s := .set) k
    let f := (((((disagreement T E S).fix (s := .set) i.val).fix
      (s := .set) j.val).fix (s := .set) h).fix (s := .set) k)
    obtain ⟨c,hc⟩ := ClassTemplate.comprehension T f
    refine ⟨c,fun l => (hc l.val).trans ?_⟩
    simp only [f,disagreement,through,ClassTemplate.holds_fix,
      ClassTemplate.holds_conj,ClassTemplate.holds_disj,ClassTemplate.holds_neg,
      ClassTemplate.holds_all,ClassTemplate.holds_iff,ClassTemplate.holds_at3,
      holds_ord,holds_eq,holds_mem,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    have hg (r : N.Ordinal) : N.OrdinalSet l.val ∧ (l.val = r.val ∨ N.mem l.val r.val) ↔
        (O).Through l r :=
      ⟨fun a => a.2.imp Subtype.ext id,fun b => ⟨l.property,b.imp (congrArg Subtype.val) id⟩⟩
    refine (and_congr (and_congr (hg i) (hg j)) (not_congr
      ⟨fun hEq => T.extensionality _ _ fun z =>
        (outputMember_correct T E S l h z).symm.trans
          ((hEq z).trans (outputMember_correct T E S l k z)),
      fun e z => (outputMember_correct T E S l h z).trans
        (by rw [e]; exact (outputMember_correct T E S l k z).symm)⟩)).trans and_assoc
  historyGraph := by
    obtain ⟨c,hc⟩ := ClassTemplate.comprehension T (goodPair T E S)
    refine ⟨c,?_⟩
    intro j h
    constructor
    · rintro ⟨p,hp,hpc⟩
      have hh := (hc p).mp hpc
      simp only [goodPair,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_atom,
        holds_ord,ClassTemplate.holds_at2,TwoSortedModel.Valuation.push,TwoSortedModel.domain] at hh
      obtain ⟨i,k,hpair,hi,hgood⟩ := hh
      change N.OrderedPair p i k at hpair
      obtain ⟨e₁,e₂⟩ := T.orderedPair_coordinates hpair hp
      subst i
      subst k
      exact (good_correct T E S j h).mp hgood
    · intro hgood
      refine ⟨T.orderedPair j.val h,T.orderedPair_spec j.val h,?_⟩
      apply (hc _).mpr
      simp only [goodPair,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_atom,
        holds_ord,ClassTemplate.holds_at2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
      exact ⟨j.val,h,T.orderedPair_spec j.val h,j.property,(good_correct T E S j h).mpr hgood⟩

noncomputable def hierarchy : Hierarchy C S.scheme :=
  (E.historyEncoding T).hierarchy T S.scheme (classRepresentations T E S)

/-- The output labels of the internally constructed hierarchy form a
represented class, including for externally ill-founded set models. -/
theorem admittedClass :
    ∃ c : Cl, ∀ q, N.inClass (E.encode q) c ↔ (hierarchy T E S).admitted q := by
  let p : ClassTemplate N [.set] :=
    ClassTemplate.ex .set (ClassTemplate.ex .set ((E.graph.at3 v1 v0 v2).conj
      (ClassTemplate.ex .set (((good T E S).at2 v2 v0).conj
        ((outputMember T E S).at3 v2 v0 v3)))))
  obtain ⟨c,hc⟩ := ClassTemplate.comprehension T p
  refine ⟨c,fun q => (hc (E.encode q)).trans ?_⟩
  simp only [p,ClassTemplate.holds_ex,ClassTemplate.holds_conj,E.graph_at,ClassTemplate.holds_at2,
    ClassTemplate.holds_at3,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  let B := (E.historyEncoding T).codedStages T S.scheme (classRepresentations T E S)
  constructor
  · rintro ⟨_,_,⟨i,rfl,_⟩,h,hgood,hm⟩
    have eq := ((A).history_exists S.scheme
      ((E.historyEncoding T).historyPrinciples T S.scheme (classRepresentations T E S)) i).choose_spec.2
        h ((good_correct T E S i h).mp hgood)
    let P := (E.historyEncoding T).historyPrinciples T S.scheme (classRepresentations T E S)
    change h = (A).historyAt S.scheme P i at eq
    have hq : (C).mem q (B.levels i) := by
      change (C).mem q ((A).output S.scheme i ((A).historyAt S.scheme P i))
      rw [← eq]
      exact (outputMember_correct T E S i h _).mp hm
    exact ((B.mem_levels i q).mp hq).2
  · intro ha
    let P := (E.historyEncoding T).historyPrinciples T S.scheme (classRepresentations T E S)
    let h := (A).historyAt S.scheme P q.1
    have hq : (C).mem q (B.levels q.1) := (B.mem_levels q.1 q).mpr ⟨rfl,ha⟩
    exact ⟨q.1.val,q.2,⟨q.1,rfl,rfl⟩,h,
      (good_correct T E S q.1 h).mpr ((A).historyAt_good S.scheme P q.1),
      (outputMember_correct T E S q.1 h _).mpr hq⟩


end

end RepresentedHistories
end Mereology
