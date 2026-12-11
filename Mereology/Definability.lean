import Mereology.Core

open Lean Meta Elab Tactic

namespace Mereology

private structure Reification where
  next : Nat
  parameters : Array (Expr × Nat) := #[]

private abbrev ReifyM := StateT Reification MetaM

private def allocate : ReifyM Nat := do
  let n := (← get).next
  modify fun s => { s with next := n + 1 }
  return n

private def variableCode (bound : Array (Expr × Nat)) (e : Expr) : ReifyM Nat := do
  if let some (_, index) := bound.find? (fun (v, _) => e == v) then
    return index
  unless e.isFVar do
    throwError "expected an object variable in a first-order formula, found {e}"
  if let some (_, index) := (← get).parameters.find? (fun (v, _) => e == v) then
    return index
  let index ← allocate
  modify fun s => { s with parameters := s.parameters.push (e, index) }
  return index

private partial def reify (dom model : Expr) (bound : Array (Expr × Nat))
    (p : Expr) : ReifyM Expr := do
  let p ← instantiateMVars p.headBeta
  if let .fvar id := p.getAppFn then
    if let some val := (← id.getDecl).value? then
      return ← reify dom model bound (mkAppN val p.getAppArgs)
  let args := p.getAppArgs
  let head := p.getAppFn
  let binary (ctor : Name) (i j : Expr) : ReifyM Expr := do
    return mkApp2 (mkConst ctor) (← reify dom model bound i) (← reify dom model bound j)
  let relation (ctor : Name) (i j : Expr) : ReifyM Expr := do
    return mkApp2 (mkConst ctor) (mkNatLit (← variableCode bound i))
      (mkNatLit (← variableCode bound j))
  match head.constName? with
  | some name =>
    if name == ``False then return mkConst ``Formula.falsum
    if name == ``True then return mkApp (mkConst ``Formula.neg) (mkConst ``Formula.falsum)
    if name == ``Eq then return ← relation ``Formula.equal args[1]! args[2]!
    if name == ``And then return ← binary ``Formula.conj args[0]! args[1]!
    if name == ``Or then return ← binary ``Formula.disj args[0]! args[1]!
    if name == ``Iff then return ← binary ``Formula.iff args[0]! args[1]!
    if name == ``Not then return mkApp (mkConst ``Formula.neg) (← reify dom model bound args[0]!)
    if name == ``LanguageStructure.part || name == ``LanguageStructure.labels then
      unless ← isDefEq args[args.size - 3]! model do
        throwError "a different structure occurs in {p}"
      let ctor := if name == ``LanguageStructure.part then ``Formula.part else ``Formula.labels
      return ← relation ctor args[args.size - 2]! args[args.size - 1]!
    if name == ``Exists then
      unless ← isDefEq args[0]! dom do
        throwError "first-order existential quantifier has the wrong domain in {p}"
      let idx ← allocate
      let st ← get
      let (code, st') ← withLocalDeclD `object dom fun x =>
        (reify dom model (bound.push (x, idx)) (mkApp args[1]! x)).run st
      set st'
      return mkApp2 (mkConst ``Formula.ex) (mkNatLit idx) code
  | none => pure ()
  if let .forallE n ty body bi := p then
    if ← isDefEq ty dom then
      let idx ← allocate
      let st ← get
      let (code, st') ← withLocalDecl n bi ty fun x =>
        (reify dom model (bound.push (x, idx)) (body.instantiate1 x)).run st
      set st'
      return mkApp2 (mkConst ``Formula.all) (mkNatLit idx) code
    if !body.hasLooseBVars then return ← binary ``Formula.imp ty body
  if let some p' ← unfoldDefinition? p then
    return ← reify dom model bound p'
  throwError "not a formula in the parthood/labeling language: {p}"

elab "first_order" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← goal.getType
  let args := target.getAppArgs
  let arity ← if target.isAppOf ``Definable₁ then pure 1 else
    if target.isAppOf ``Definable₂ then pure 2 else
      throwError "first_order expects Definable₁ or Definable₂"
  let dom := args[0]!
  let model := args[1]!
  let p := args[2]!
  let (code, state) ← withLocalDeclD `input dom fun x =>
    if arity == 1 then (reify dom model #[(x, 0)] (mkApp p x)).run { next := 1}
    else withLocalDeclD `input₂ dom fun y =>
      (reify dom model #[(x, 0),(y, 1)] (mkApp2 p x y)).run { next := 2}
  let default ← match state.parameters[0]? with
    | some (v, _) => pure v
    | none =>
      let nonempty ← mkAppM ``Nonempty #[dom]
      let inst ← synthInstance nonempty
      mkAppOptM ``Classical.choice #[some dom, some inst]
  let mut valuation ← withLocalDeclD `i (mkConst ``Nat) fun i => mkLambdaFVars #[i] default
  for (param, idx) in state.parameters do
    valuation ← mkAppM ``assign #[valuation, mkNatLit idx, param]
  let fs ← Term.exprToSyntax code
  let vs ← Term.exprToSyntax valuation
  if arity == 1 then
    evalTactic (← `(tactic| unfold Definable₁))
  else
    evalTactic (← `(tactic| unfold Definable₂))
  evalTactic (← `(tactic| refine ⟨$fs, $vs, ?_⟩))
  if arity == 1 then
    evalTactic (← `(tactic| intro x))
  else
    evalTactic (← `(tactic| intro x y))
  evalTactic (← `(tactic| exact Iff.rfl))

end Mereology
