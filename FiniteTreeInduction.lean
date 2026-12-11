import Mereology.AmbientED

namespace Mereology.AmbientProfileTrees

open OrdinalStages
open ClassTemplate (val1 val2)

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1

local notation "K" => model T E H A
local notation "P" => leaves T E H A
local notation "mark" => marker T E H A

private noncomputable def markerTest (f : Paired.Formula) (v : Nat → Aggregate T E H A) :
    ClassTemplate N [.set] :=
  let I := interpretation T E H A
  let body : ClassTemplate N [.class,.set,.set] :=
    (((markerCoding T E H A).graph.at2 v2 v1).conj (RepresentedProfiles.singleton v1 v0)).conj
      ((I.unaryFormula f v).at1 v0)
  ((body.ex .class).ex .set)

private theorem markerTest_correct (f : Paired.Formula) (v : Nat → Aggregate T E H A) (i : N.Ordinal) :
    (markerTest T E H A f v).holds (val1 N i.val) ↔ f.realize K (assign v 0 (mark i)) := by
  simp only [markerTest,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_at2,
    ClassTemplate.holds_at1,RepresentedProfiles.holds_singleton,val1,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨x,c,⟨hx,hc⟩,ht⟩
    obtain rfl := ((markerCoding T E H A).graph_correct i x).mp hx
    let q := (markerCoding T E H A).tree i
    let X := AmbientTreeAggregates.singleton T P q
    have he : c = X.val := T.classExtensionality _ _ (fun y =>
      (hc y).trans (AmbientTreeAggregates.singleton_covers T P q y).symm)
    have e : X = mark i := (copied_single T E H A (.inl i)).symm
    have h : ((interpretation T E H A).unaryFormula f v).holds (val1 N (s := .class) X.val) :=
      he ▸ ht
    exact e ▸ ((interpretation T E H A).unary_correct f v X).mp h
  · intro h
    let q := (markerCoding T E H A).tree i
    let X := AmbientTreeAggregates.singleton T P q
    have e : X = mark i := (copied_single T E H A (.inl i)).symm
    exact ⟨_,X.val,⟨((markerCoding T E H A).graph_correct i _).mpr rfl,
      AmbientTreeAggregates.singleton_covers T P q⟩,
      ((interpretation T E H A).unary_correct f v X).mpr (e.symm ▸ h)⟩

/-- The semantic induction audit for arbitrary formulas in the paired
language on the actual finite-tree model. -/
theorem induction_below_omega (f : Paired.Formula) (v : Nat → Aggregate T E H A)
    (ω : N.Ordinal) (hLeast : ∀ j : N.Ordinal, T.ordinalFrame.IsLimit j →
      j = ω ∨ T.ordinalFrame.lt ω j)
    (hZero : f.realize K (assign v 0 (mark T.ordinalFrame.zero)))
    (hSucc : ∀ a b, (K).Next a b → (K).toLanguageStructure.Below b (mark ω) →
      f.realize K (assign v 0 a) → f.realize K (assign v 0 b)) :
    ∀ a, (K).Index (mark ω) a → f.realize K (assign v 0 a) := by
  intro a ha
  obtain ⟨i,rfl⟩ := (type_iff_marker T E H A).mp ha.1
  classical
  apply Classical.byContradiction
  intro hn
  let below : ClassTemplate N [.set] := (ClassTemplate.atom (.setMem v1 v0)).fix (s := .set) ω.val
  let F := below.conj (markerTest T E H A f v).neg
  have Fspec (j : N.Ordinal) : F.holds (val1 N j.val) ↔ T.ordinalFrame.lt j ω ∧
      ¬ f.realize K (assign v 0 (mark j)) := by
    simp only [F,below,ClassTemplate.holds_conj,ClassTemplate.holds_fix,ClassTemplate.holds_atom,
      ClassFormula.holds,ClassTemplate.holds_neg,val1,TwoSortedModel.Valuation.push]
    exact and_congr Iff.rfl (not_congr (markerTest_correct T E H A f v j))
  obtain ⟨j,hj,hmin⟩ := ClassTemplate.ordinalPredicate_least T F
    ⟨i,(Fspec i).mpr ⟨(marker_below T E H A).mp ha.2,hn⟩⟩
  have hh := (Fspec j).mp hj
  rcases T.ordinalFrame.zero_or_succ_or_limit j with rfl | ⟨k,rfl⟩ | hl
  · exact hh.2 hZero
  · have hk := T.ordinalFrame.lt_succ k
    have hkw := T.ordinalFrame.trans hk hh.1
    have hOk : f.realize K (assign v 0 (mark k)) := by
      apply Classical.byContradiction
      intro hBad
      have hne : k ≠ T.ordinalFrame.succ k := fun e => T.ordinalFrame.irrefl k ((congrArg (T.ordinalFrame.lt k) e).mpr hk)
      exact T.ordinalFrame.asymm hk (hmin k ((Fspec k).mpr ⟨hkw,hBad⟩) hne)
    exact hh.2 (hSucc _ _ ((next_iff T E H A).mpr rfl) ((marker_below T E H A).mpr hh.1) hOk)
  · rcases hLeast j hl with rfl | h
    · exact T.ordinalFrame.irrefl _ hh.1
    · exact T.ordinalFrame.asymm hh.1 h

#print axioms induction_below_omega

end Mereology.AmbientProfileTrees
