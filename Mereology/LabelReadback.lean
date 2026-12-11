import Mereology.LabelDecodeUniqueness
import Mereology.GraphPairFormula
import Mereology.HODNaming

namespace Mereology
open LanguageStructure OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable {D : Type u}

namespace MarkerSyntax

set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

attribute [local irreducible] MarkerSyntax.codeSyntax MarkerSyntax.equalSyntax
  MarkerSyntax.memberSyntax MarkerSyntax.ordinalSyntax

private def encodedClause (M : LanguageStructure D) (E : OpenFormula D 3) :
    Defined M 3 (fun t => ∃ a, M.labels a (t 1) ∧
      E.eval M (extend (t 0) (extend a (extend (t 2) Fin.elim0)))) := by open_formula

def encoded (M : LanguageStructure D) :
    Defined M 3 (fun t => M.EncodedValue (t 0) (t 1) (t 2)) := by
  let E := RepresentedProfiles.edgeFormula M
  refine ⟨(encodedClause M E.formula).formula,fun t => ((encodedClause M E.formula).correct t).trans ?_⟩
  simp only [E.correct]
  rfl

def pairSyntax (M : LanguageStructure D) : OpenFormula D 4 :=
  GraphInterpretation.translate M (0 : Fin 4) (extend 1 (extend 2 (extend 3 Fin.elim0)))
    SetFormula.orderedPair

def pairEval (M : LanguageStructure D) (d q i p : D) : Prop :=
  (pairSyntax M).eval M (extend d (extend q (extend i (extend p Fin.elim0))))


private def readClause (M : LanguageStructure D) (En Eq Mem Ord : OpenFormula D 3)
    (C : OpenFormula D 2) (P : OpenFormula D 4) :
    Defined M 3 (fun t => ∃ g f r, M.HasType (t 1) g ∧
      (∀ x, M.GradeAtMost g x →
        (∃ q, En.eval M (extend f (extend x (extend q Fin.elim0)))) ∧
        ∀ q, En.eval M (extend f (extend x (extend q Fin.elim0))) →
          C.eval M (extend (t 0) (extend q Fin.elim0)) ∧
          ∃ h o u, M.HasType x h ∧ Ord.eval M (extend (t 0) (extend h (extend o Fin.elim0))) ∧
            C.eval M (extend (t 0) (extend u Fin.elim0)) ∧
            P.eval M (extend (t 0) (extend q (extend o (extend u Fin.elim0)))) ∧
            ∀ s, C.eval M (extend (t 0) (extend s Fin.elim0)) →
              (Mem.eval M (extend (t 0) (extend s (extend u Fin.elim0))) ↔
                ∃ y r, M.Member y x ∧ En.eval M (extend f (extend y (extend r Fin.elim0))) ∧
                  Eq.eval M (extend (t 0) (extend s (extend r Fin.elim0))))) ∧
        En.eval M (extend f (extend (t 1) (extend r Fin.elim0))) ∧
        C.eval M (extend (t 0) (extend (t 2) Fin.elim0)) ∧
        Eq.eval M (extend (t 0) (extend (t 2) (extend r Fin.elim0)))) := by
  open_formula

def readSyntax (M : LanguageStructure D) :
    Defined M 3 (fun t => M.LabelRead (pairEval M) (t 0) (t 1) (t 2)) := by
  let En := encoded M
  let Eq := equalSyntax M
  let Mem := memberSyntax M
  let Ord := ordinalSyntax M
  let C := codeSyntax M
  let R := readClause M En.formula Eq.formula Mem.formula Ord.formula C.formula (pairSyntax M)
  refine ⟨R.formula,fun t => (R.correct t).trans ?_⟩
  simp only [En.correct,Eq.correct,Mem.correct,Ord.correct,C.correct]
  rfl

attribute [local irreducible] OpenFormula.bare

private theorem encodedClause_bare (M : LanguageStructure D) (e : OpenFormula D 3)
    (he : e.bare = true) : (encodedClause M e).formula.bare = true := by
  simp only [encodedClause,OpenFormula.bare,OpenFormula.bareTerm_var,Bool.and_true,Bool.true_and]
  prove_bare

private theorem encoded_bare (M : LanguageStructure D) : (encoded M).formula.bare = true :=
  encodedClause_bare M (RepresentedProfiles.edgeFormula M).formula (edge_bare M)

private theorem readClause_bare (M : LanguageStructure D) (En Eq Mem Ord : OpenFormula D 3)
    (C : OpenFormula D 2) (P : OpenFormula D 4)
    (h₁ : En.bare = true) (h₂ : Eq.bare = true) (h₃ : Mem.bare = true)
    (h₄ : Ord.bare = true) (h₅ : C.bare = true) (h₆ : P.bare = true) :
    (readClause M En Eq Mem Ord C P).formula.bare = true := by
  simp (config := { maxSteps := 80000 }) only [readClause,OpenFormula.bare,OpenFormula.bareTerm_var,
    Bool.and_true,Bool.true_and]
  prove_bare

theorem read_bare (M : LanguageStructure D) : (readSyntax M).formula.bare = true :=
  readClause_bare M (encoded M).formula (equalSyntax M).formula (memberSyntax M).formula
    (ordinalSyntax M).formula (codeSyntax M).formula (pairSyntax M) (encoded_bare M) (equal_bare M) (member_bare M) (ordinal_bare M)
    (code_bare M) (GraphInterpretation.translate_bare _ _ _)

end MarkerSyntax

namespace RepresentedProfiles

variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (K : Admission T E H)

noncomputable section
set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

local notation "A" => (aggregates T E H K)
local notation "D₀" => Aggregate T E H
local notation "Met" => (A).structureOf
local notation "mk" => (A).marker
local notation "ct" => (A).contents
local notation "gv" => GradedValues.value T E H K

def markerInterpretation (core : Core (Met)) {d : D₀} (hd : (Met).Empty d)
    (G : DefinableOrdinalEnumeration N) : GraphInterpretation (Met) d N.mem where
  value := CodeValue T E H K core hd
  code_iff := fun _ => ⟨fun h => by
    obtain ⟨z,hz,_⟩ := code_value_exists T E H K core hd h
    exact ⟨z,hz⟩,fun ⟨_,hz⟩ => value_code T E H K core hd hz⟩
  onto := code_value_surjective T E H K core hd G
  equal := equivalent_value T E H K core hd
  member := member_value T E H K core hd

theorem read_pair (core : Core (Met)) {d : D₀} (hd : (Met).Empty d)
    (G : DefinableOrdinalEnumeration N) {q g p : D₀} {z i b : U}
    (vq : CodeValue T E H K core hd q z) (vg : CodeValue T E H K core hd g i)
    (vp : CodeValue T E H K core hd p b) :
    MarkerSyntax.pairEval (Met) d q g p ↔ N.OrderedPair z i b := by
  refine (GraphInterpretation.translate_correct (markerInterpretation T E H K core hd G)
    _ _ _ _ (extend z (extend i (extend b Fin.elim0))) rfl ?_).trans
    (SetFormula.orderedPair_correct N z i b)
  intro j
  exact Fin.cases vq (fun k => Fin.cases vg (fun l => Fin.cases vp (fun m => Fin.elim0 m) l) k) j

theorem labelRead_correct (B : CodedStages H) (core : Core (Met)) {d : D₀} (hd : (Met).Empty d)
    (G : DefinableOrdinalEnumeration N) (x q : D₀) :
    (Met).LabelRead (MarkerSyntax.pairEval (Met)) d x q ↔
      ∃ a : Label H, x = ct a ∧ CodeValue T E H K core hd q (gv a) := by
  constructor
  · rintro ⟨g,f,r,hg,hf,hr,hq,he⟩
    obtain ⟨i,rfl⟩ := (A).empty_iff.mp hg.2.1
    obtain ⟨a,rfl,eq⟩ := (A).typed_iff.mp hg
    change a.val.1 = i at eq
    subst i
    have vr := decoder_unique T E H K B core hd G _ (read_pair T E H K core hd G)
      a.val.1 f hf a r ((T.ordinalSucc_spec a.val.1 _).mpr (Or.inr rfl))
      ((contents_encoded T E H K f a r).mp hr)
    obtain ⟨z,vq,_⟩ := code_value_exists T E H K core hd hq
    exact ⟨a,rfl,(equivalent_value T E H K core hd vq vr).mp he ▸ vq⟩
  · rintro ⟨a,rfl,vq⟩
    obtain ⟨f,hf⟩ := exists_decoder T E H K B core hd G _ (read_pair T E H K core hd G) a.val.1
    have ha := (T.ordinalSucc_spec a.val.1 _).mpr (Or.inr rfl)
    obtain ⟨r,hr⟩ := (hf (ct a) ((grade_at_most T E H K a.val.1 _).mpr ⟨a,rfl,ha⟩)).1
    have vr := decoder_unique T E H K B core hd G _ (read_pair T E H K core hd G)
      a.val.1 f hf a r ha ((contents_encoded T E H K f a r).mp hr)
    exact ⟨mk a.val.1,f,r,(A).typed_iff.mpr ⟨a,rfl,rfl⟩,hf,hr,value_code T E H K core hd vq,
      (equivalent_value T E H K core hd vq vr).mpr rfl⟩

end
end RepresentedProfiles
end Mereology
