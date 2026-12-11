import Mereology.MarkerGraphValues

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u}

namespace MarkerSyntax

set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

private def relationSyntax (M : LanguageStructure D) :
    Defined M 4 (fun t => M.RelationOn (t 0) (t 1) (t 2) (t 3)) := by open_formula

private def aggregateSyntax (M : LanguageStructure D) :
    Defined M 2 (fun t => M.AggregateName (t 0) (t 1)) := by open_formula

private def boundSyntax (M : LanguageStructure D) :
    Defined M 2 (fun t => M.Bounded (t 0) (t 1)) := by open_formula

private def belowSyntax (M : LanguageStructure D) :
    Defined M 2 (fun t => M.Below (t 0) (t 1)) := by open_formula

private def allEdges (M : LanguageStructure D) (E : OpenFormula D 3) (R : OpenFormula D 4) (B : OpenFormula D 2) :
    Defined M 4 (fun t => M.AtomicPart (t 3) (t 1) ∧
      (∃ b, M.Empty b ∧ B.eval M (extend (t 1) (extend b Fin.elim0))) ∧
        R.eval M (extend (t 0) (extend (t 1) (extend (t 1) (extend (t 2) Fin.elim0)))) ∧
        ∀ z, M.part z (t 1) → ∃ x, M.AtomicPart x z ∧
          ∀ y, M.AtomicPart y z → ¬ E.eval M (extend (t 2) (extend x (extend y Fin.elim0)))) := by
  open_formula

def graph (M : LanguageStructure D) : Defined M 4 (fun t => M.Graph (t 0) (t 1) (t 2) (t 3)) := by
  let V := RepresentedProfiles.edgeFormula M
  let R := relationSyntax M
  let B := boundSyntax M
  let G := allEdges M V.formula R.formula B.formula
  refine ⟨G.formula,fun t => (G.correct t).trans ?_⟩
  simp only [V.correct,R.correct,B.correct]
  rfl

private def graphNames (M : LanguageStructure D) (G : OpenFormula D 4) (P : OpenFormula D 3) (A : OpenFormula D 2) :
    Defined M 5 (fun t =>
      G.eval M (extend (t 0) (extend (t 1) (extend (t 2) (extend (t 3) Fin.elim0)))) ∧
      ∃ a e p, A.eval M (extend (t 1) (extend a Fin.elim0)) ∧
        A.eval M (extend (t 2) (extend e Fin.elim0)) ∧
        P.eval M (extend a (extend e (extend p Fin.elim0))) ∧
        P.eval M (extend p (extend (t 3) (extend (t 4) Fin.elim0)))) := by
  open_formula

def graphName (M : LanguageStructure D) :
    Defined M 5 (fun t => M.GraphName (t 0) (t 1) (t 2) (t 3) (t 4)) := by
  let G := graph M
  let P := RepresentedProfiles.pairFormula M
  let A := aggregateSyntax M
  let N := graphNames M G.formula P.formula A.formula
  refine ⟨N.formula,fun t => (N.correct t).trans ?_⟩
  simp only [G.correct,P.correct,A.correct]
  rfl

private def markerCodes (M : LanguageStructure D) (G : OpenFormula D 5) :
    Defined M 2 (fun t => ∃ a e r,
      G.eval M (extend (t 0) (extend a (extend e (extend r (extend (t 1) Fin.elim0))))) ∧
        ∀ x, M.AtomicPart x a → M.Empty x) := by open_formula

def codeSyntax (M : LanguageStructure D) :
    Defined M 2 (fun t => M.IsMarkerCode (t 0) (t 1)) := by
  let G := graphName M
  refine ⟨(markerCodes M G.formula).formula,fun t =>
    ((markerCodes M G.formula).correct t).trans ?_⟩
  simp only [G.correct,IsMarkerCode,MarkerGraph]
  constructor
  · rintro ⟨a,e,r,h,ha⟩
    exact ⟨a,e,r,h,h.1,ha⟩
  · rintro ⟨a,e,r,h,_,ha⟩
    exact ⟨a,e,r,h,ha⟩

private def relatedForm (M : LanguageStructure D) (E : OpenFormula D 3) (R : OpenFormula D 4) :
    Defined M 7 (fun t => ∃ r,
      (R.eval M (extend (t 0) (extend (t 1) (extend (t 4) (extend r Fin.elim0)))) ∧
        (∀ x y x', E.eval M (extend r (extend x (extend y Fin.elim0))) →
          E.eval M (extend (t 2) (extend x (extend x' Fin.elim0))) →
          ∃ y', E.eval M (extend (t 5) (extend y (extend y' Fin.elim0))) ∧
            E.eval M (extend r (extend x' (extend y' Fin.elim0)))) ∧
        (∀ x y y', E.eval M (extend r (extend x (extend y Fin.elim0))) →
          E.eval M (extend (t 5) (extend y (extend y' Fin.elim0))) →
          ∃ x', E.eval M (extend (t 2) (extend x (extend x' Fin.elim0))) ∧
            E.eval M (extend r (extend x' (extend y' Fin.elim0))))) ∧
      E.eval M (extend r (extend (t 3) (extend (t 6) Fin.elim0)))) := by open_formula

private def related (M : LanguageStructure D) :
    Defined M 7 (fun t => M.Related (t 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) := by
  let E := RepresentedProfiles.edgeFormula M
  let R := relationSyntax M
  let C := relatedForm M E.formula R.formula
  refine ⟨C.formula,fun t => (C.correct t).trans ?_⟩
  simp only [E.correct,R.correct]
  rfl

private def twoGraphs (M : LanguageStructure D) (G : OpenFormula D 5) (R : OpenFormula D 7) :
    Defined M 3 (fun t => ∃ a e x b f y,
      G.eval M (extend (t 0) (extend a (extend e (extend x (extend (t 1) Fin.elim0))))) ∧
      G.eval M (extend (t 0) (extend b (extend f (extend y (extend (t 2) Fin.elim0))))) ∧
      R.eval M (extend (t 0) (extend a (extend e (extend x (extend b (extend f (extend y Fin.elim0)))))))) := by
  open_formula

def equalSyntax (M : LanguageStructure D) :
    Defined M 3 (fun t => M.EquivalentCodes (t 0) (t 1) (t 2)) := by
  let G := graphName M
  let R := related M
  refine ⟨(twoGraphs M G.formula R.formula).formula,fun t =>
    ((twoGraphs M G.formula R.formula).correct t).trans ?_⟩
  simp only [G.correct,R.correct]
  rfl

private def memberForm (M : LanguageStructure D) (E : OpenFormula D 3) (R : OpenFormula D 7) :
    Defined M 7 (fun t => ∃ z,
      E.eval M (extend (t 5) (extend (t 6) (extend z Fin.elim0))) ∧
      R.eval M (extend (t 0) (extend (t 1) (extend (t 2) (extend (t 3) (extend (t 4)
        (extend (t 5) (extend z Fin.elim0)))))))) := by open_formula

def memberSyntax (M : LanguageStructure D) :
    Defined M 3 (fun t => M.CodeMember (t 0) (t 1) (t 2)) := by
  let G := graphName M
  let R := related M
  let E := RepresentedProfiles.edgeFormula M
  let V := memberForm M E.formula R.formula
  refine ⟨(twoGraphs M G.formula V.formula).formula,fun t =>
    ((twoGraphs M G.formula V.formula).correct t).trans ?_⟩
  simp only [G.correct,V.correct,E.correct,R.correct]
  rfl

private def ordinalForm (M : LanguageStructure D) (G : OpenFormula D 5) (E : OpenFormula D 3)
    (B : OpenFormula D 2) :
    Defined M 3 (fun t => ∃ a e,
      G.eval M (extend (t 0) (extend a (extend e (extend (t 1) (extend (t 2) Fin.elim0))))) ∧
      (∀ x, M.AtomicPart x a ↔ M.Empty x ∧ (x = t 1 ∨ B.eval M (extend x (extend (t 1) Fin.elim0)))) ∧
      (∀ x y, E.eval M (extend e (extend x (extend y Fin.elim0))) ↔
        M.AtomicPart x a ∧ M.AtomicPart y a ∧ B.eval M (extend y (extend x Fin.elim0)))) := by
  open_formula

def ordinalSyntax (M : LanguageStructure D) :
    Defined M 3 (fun t => M.MarkerOrdinalCode (t 0) (t 1) (t 2)) := by
  let G := graphName M
  let E := RepresentedProfiles.edgeFormula M
  let B := belowSyntax M
  let O := ordinalForm M G.formula E.formula B.formula
  refine ⟨O.formula,fun t => (O.correct t).trans ?_⟩
  simp only [G.correct,E.correct,B.correct]
  rfl

open Lean Elab Tactic Meta in
elab "bare_step" : tactic => withMainContext do
  let target ← instantiateMVars (← (← getMainGoal).getType)
  if target.isForall then
    let body := target.bindingBody!
    let args := body.getAppArgs
    if args.size == 3 && args[1]!.isAppOf ``OpenFormula.bareTerm &&
        args[1]!.getAppArgs.back!.isAppOf ``extend then
      evalTactic (← `(tactic| apply (OpenFormula.bareTerms_extend _ _).mpr; constructor))
    else
      evalTactic (← `(tactic| exact OpenFormula.bareTerms_empty))
  else if target.isAppOfArity ``Eq 3 then
    let lhs := target.getAppArgs[1]!
    if lhs.isAppOf ``Bool.and then
      evalTactic (← `(tactic| apply Bool.and_eq_true_iff.mpr; constructor))
    else if lhs.isAppOf ``OpenFormula.bare && lhs.getAppArgs.back!.isAppOf ``OpenFormula.subst then
      evalTactic (← `(tactic| apply OpenFormula.bare_subst))
    else if lhs.isAppOf ``OpenFormula.bareTerm then
      evalTactic (← `(tactic| rfl))
    else
      evalTactic (← `(tactic| first | assumption | rfl))
  else
    evalTactic (← `(tactic| first | assumption | trivial))

macro "prove_bare" : tactic => `(tactic| repeat' bare_step)

attribute [local irreducible] OpenFormula.bare
theorem edge_bare (M : LanguageStructure D) :
    (RepresentedProfiles.edgeFormula M).formula.bare = true := by
  simp (config := { maxSteps := 100000 }) only [RepresentedProfiles.edgeFormula,OpenFormula.bare,
    OpenFormula.bareTerm,Bool.and_true]

private theorem relation_bare (M : LanguageStructure D) :
    (relationSyntax M).formula.bare = true := by
  simp (config := { maxSteps := 100000 }) only [relationSyntax,OpenFormula.bare,
    OpenFormula.bareTerm,Bool.and_true]

private theorem bound_bare (M : LanguageStructure D) :
    (boundSyntax M).formula.bare = true := by
  simp (config := { maxSteps := 100000 }) only [boundSyntax,OpenFormula.bare,
    OpenFormula.bareTerm,Bool.and_true]

private theorem allEdges_bare (M : LanguageStructure D)
    (e : OpenFormula D 3) (r : OpenFormula D 4) (b : OpenFormula D 2)
    (he : e.bare = true) (hr : r.bare = true) (hb : b.bare = true) :
    (allEdges M e r b).formula.bare = true := by
  simp only [allEdges,OpenFormula.bare,OpenFormula.bareTerm_var,Bool.and_true]
  prove_bare

private theorem graph_bare (M : LanguageStructure D) : (graph M).formula.bare = true :=
  allEdges_bare M (RepresentedProfiles.edgeFormula M).formula (relationSyntax M).formula
    (boundSyntax M).formula (edge_bare M) (relation_bare M) (bound_bare M)

private theorem graphNames_bare (M : LanguageStructure D)
    (g : OpenFormula D 4) (p : OpenFormula D 3) (a : OpenFormula D 2)
    (hg : g.bare = true) (hp : p.bare = true) (ha : a.bare = true) :
    (graphNames M g p a).formula.bare = true := by
  simp only [graphNames,OpenFormula.bare]
  prove_bare

private theorem graphName_bare (M : LanguageStructure D) : (graphName M).formula.bare = true :=
  graphNames_bare M (graph M).formula (RepresentedProfiles.pairFormula M).formula
    (aggregateSyntax M).formula (graph_bare M)
    (by simp (config := { maxSteps := 100000 }) only
      [RepresentedProfiles.pairFormula,OpenFormula.bare,OpenFormula.bareTerm,Bool.and_true])
    (by simp (config := { maxSteps := 100000 }) only
      [aggregateSyntax,OpenFormula.bare,OpenFormula.bareTerm,Bool.and_true])

private theorem markerCodes_bare (M : LanguageStructure D) (g : OpenFormula D 5)
    (hg : g.bare = true) : (markerCodes M g).formula.bare = true := by
  simp only [markerCodes,OpenFormula.bare,OpenFormula.bareTerm_var,Bool.and_true]
  prove_bare

theorem code_bare (M : LanguageStructure D) : (codeSyntax M).formula.bare = true :=
  markerCodes_bare M (graphName M).formula (graphName_bare M)

private theorem relatedForm_bare (M : LanguageStructure D)
    (e : OpenFormula D 3) (r : OpenFormula D 4)
    (he : e.bare = true) (hr : r.bare = true) :
    (relatedForm M e r).formula.bare = true := by
  simp only [relatedForm,OpenFormula.bare]
  prove_bare

private theorem related_bare (M : LanguageStructure D) : (related M).formula.bare = true :=
  relatedForm_bare M (RepresentedProfiles.edgeFormula M).formula (relationSyntax M).formula
    (edge_bare M) (relation_bare M)

private theorem twoGraphs_bare (M : LanguageStructure D)
    (g : OpenFormula D 5) (r : OpenFormula D 7) (hg : g.bare = true) (hr : r.bare = true) :
    (twoGraphs M g r).formula.bare = true := by
  simp only [twoGraphs,OpenFormula.bare]
  prove_bare

theorem equal_bare (M : LanguageStructure D) : (equalSyntax M).formula.bare = true :=
  twoGraphs_bare M (graphName M).formula (related M).formula (graphName_bare M) (related_bare M)

private theorem memberForm_bare (M : LanguageStructure D) (e : OpenFormula D 3)
    (r : OpenFormula D 7) (he : e.bare = true) (hr : r.bare = true) :
    (memberForm M e r).formula.bare = true := by
  simp only [memberForm,OpenFormula.bare]
  prove_bare

theorem member_bare (M : LanguageStructure D) : (memberSyntax M).formula.bare = true :=
  twoGraphs_bare M (graphName M).formula
    (memberForm M (RepresentedProfiles.edgeFormula M).formula (related M).formula).formula
    (graphName_bare M)
    (memberForm_bare M (RepresentedProfiles.edgeFormula M).formula (related M).formula
      (edge_bare M) (related_bare M))

private theorem ordinalForm_bare (M : LanguageStructure D)
    (g : OpenFormula D 5) (e : OpenFormula D 3) (b : OpenFormula D 2)
    (hg : g.bare = true) (he : e.bare = true) (hb : b.bare = true) :
    (ordinalForm M g e b).formula.bare = true := by
  simp only [ordinalForm,OpenFormula.bare,OpenFormula.bareTerm_var,Bool.and_true]
  prove_bare

theorem ordinal_bare (M : LanguageStructure D) : (ordinalSyntax M).formula.bare = true :=
  ordinalForm_bare M (graphName M).formula (RepresentedProfiles.edgeFormula M).formula
    (belowSyntax M).formula (graphName_bare M) (edge_bare M)
    (by simp (config := { maxSteps := 100000 }) only
      [belowSyntax,OpenFormula.bare,OpenFormula.bareTerm,Bool.and_true])

end MarkerSyntax
end Mereology
