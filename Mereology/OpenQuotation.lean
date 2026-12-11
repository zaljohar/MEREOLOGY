import Mereology.OpenFormula

open Lean Meta Elab Tactic

namespace Mereology

theorem OpenTerm.eval_extend (a : OpenTerm D m) (t : Fin n → OpenTerm D m)
    (v : Fin m → D) :
    (fun i => (extend a t i).eval v) = extend (a.eval v) (fun i => (t i).eval v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem OpenTerm.eval_empty (v : Fin m → D) :
    (fun i => (Fin.elim0 i : OpenTerm D m).eval v) = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

private def finValue (n i : Nat) : MetaM Expr :=
  mkAppOptM ``OfNat.ofNat #[some (mkApp (mkConst ``Fin) (mkNatLit n)), some (mkNatLit i), none]

private def quoteTerm (level : Level) (dom : Expr) (vars : Array Expr) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let e ← if e.isFVar then pure e else whnf e
  let n := mkNatLit vars.size
  for i in [:vars.size] do
    if e == vars[i]! || (e.getAppFn == vars[i]!.getAppFn && (← isDefEq e vars[i]!)) then
      let j ← finValue vars.size i
      return mkAppN (mkConst ``OpenTerm.var [level]) #[dom, n, j]
  unless e.isFVar do
    throwError "expected a variable or fixed parameter in the open formula, found {e}"
  return mkAppN (mkConst ``OpenTerm.param [level]) #[dom, n, e]

/-- Quote the original relational language, with substitution of a supplied
open formula at a predicate position. -/
private partial def quoteOpen (level : Level) (dom model : Expr) (vars : Array Expr) (p : Expr) :
    MetaM Expr := do
  let p ← instantiateMVars p.headBeta
  let args := p.getAppArgs
  let head := p.getAppFn
  if let .fvar id := head then
    if let some val := (← id.getDecl).value? then
      return ← quoteOpen level dom model vars (mkAppN val args)
  let openCtor (ctor : Name) (args : Array Expr) :=
    mkAppN (mkConst ctor [level]) (#[dom, mkNatLit vars.size] ++ args)
  let falsum := openCtor ``OpenFormula.falsum #[]
  let binary (ctor : Name) (p q : Expr) := do
    let p ← quoteOpen level dom model vars p
    let q ← quoteOpen level dom model vars q
    return openCtor ctor #[p, q]
  let relation (ctor : Name) (a b : Expr) := do
    let a ← quoteTerm level dom vars a
    let b ← quoteTerm level dom vars b
    return openCtor ctor #[a, b]
  if let some name := head.constName? then
    if name == ``False then return falsum
    if name == ``True then return openCtor ``OpenFormula.neg #[falsum]
    if name == ``Eq then return ← relation ``OpenFormula.equal args[1]! args[2]!
    if name == ``And then return ← binary ``OpenFormula.conj args[0]! args[1]!
    if name == ``Or then return ← binary ``OpenFormula.disj args[0]! args[1]!
    if name == ``Iff then return ← binary ``OpenFormula.iff args[0]! args[1]!
    if name == ``Not then
      return openCtor ``OpenFormula.neg #[← quoteOpen level dom model vars args[0]!]
    if name == ``LanguageStructure.part || name == ``LanguageStructure.labels then
      unless ← isDefEq args[1]! model do
        throwError "a different structure occurs in {p}"
      let ctor := if name == ``LanguageStructure.part then ``OpenFormula.part
        else ``OpenFormula.labels
      return ← relation ctor args[2]! args[3]!
    if name == ``Exists then
      unless ← isDefEq args[0]! dom do
        throwError "open formula existential quantifier has the wrong domain in {p}"
      let c ← withLocalDeclD `object dom fun x =>
        quoteOpen level dom model (#[x] ++ vars) (mkApp args[1]! x)
      return openCtor ``OpenFormula.ex #[c]
    if name == ``OpenFormula.eval then
      let formulaType ← whnf (← inferType args[4]!)
      unless ← isDefEq args[2]! model do
        throwError "a formula is evaluated in a different structure in {p}"
      let some n ← getNatValue? (← whnf formulaType.appArg!) |
        throwError "the number of substitution slots must be a numeral in {p}"
      let termType := mkAppN (mkConst ``OpenTerm [level]) #[dom, mkNatLit vars.size]
      let mut s ← withLocalDeclD `i (mkApp (mkConst ``Fin) (mkNatLit 0)) fun i => do
        mkLambdaFVars #[i] (← mkAppOptM ``Fin.elim0 #[some termType, some i])
      for i in [:n] do
        let j := n - 1 - i
        let t ← quoteTerm level dom vars (mkApp args[3]! (← finValue n j))
        s := mkAppN (mkConst ``extend [level]) #[termType, mkNatLit i, t, s]
      return mkAppN (mkConst ``OpenFormula.subst [level])
        #[dom, mkNatLit n, mkNatLit vars.size, s, args[4]!]
  if let .forallE n ty body bi := p then
    if ← isDefEq ty dom then
      let c ← withLocalDecl n bi ty fun x =>
        quoteOpen level dom model (#[x] ++ vars) (body.instantiate1 x)
      return openCtor ``OpenFormula.all #[c]
    if !body.hasLooseBVars then return ← binary ``OpenFormula.imp ty body
  if let some p' ← unfoldDefinition? p then
    return ← quoteOpen level dom model vars p'
  throwError "not a formula in the open parthood and labeling language: {p}"

elab "open_formula" : tactic => withMainContext do
  let target ← (← getMainGoal).getType
  unless target.isAppOf ``Defined do throwError "open_formula expects a Defined goal"
  let args := target.getAppArgs
  let dom := args[0]!
  let model := args[1]!
  let some n ← getNatValue? args[2]! | throwError "expected a numeral for the context size"
  let .sort (.succ level) ← whnf (← inferType dom) |
    throwError "expected an object domain in a type universe"
  let valuationType ← mkArrow (mkApp (mkConst ``Fin) (mkNatLit n)) dom
  let c ← withLocalDeclD `values valuationType fun v => do
    let mut vars := #[]
    for i in [:n] do vars := vars.push (mkApp v (← finValue n i))
    quoteOpen level dom model vars (mkApp args[3]! v)
  let hasSplice := (c.find? (fun e => e.isConstOf ``OpenFormula.subst)).isSome
  let c ← Term.exprToSyntax c
  evalTactic (← `(tactic| refine ⟨$c, ?_⟩))
  evalTactic (← `(tactic| intro v))
  if hasSplice then
    evalTactic (← `(tactic| simp (config := { maxSteps := 80000 }) only [OpenFormula.eval, OpenFormula.eval_subst,
      OpenTerm.eval_extend, OpenTerm.eval_empty] <;> simp (config := { maxSteps := 80000 }) only [OpenTerm.eval] <;> exact Iff.rfl))
  else
    evalTactic (← `(tactic| exact Iff.rfl))

end Mereology
