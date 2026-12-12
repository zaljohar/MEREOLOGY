import Mereology.PairedSoundness
import Lean

open Lean Meta Elab Tactic

namespace Mereology.Paired

private def Formula.disj (p q : Formula) : Formula := .neg (.conj (.neg p) (.neg q))
private def Formula.imp (p q : Formula) : Formula := .neg (.conj p (.neg q))
private def Formula.all (i : Nat) (p : Formula) : Formula := .neg (.ex i (.neg p))
private def Formula.iff (p q : Formula) : Formula := .conj (p.imp q) (q.imp p)

private theorem realize_disj {D} (M : Structure D) v p q :
    (Formula.disj p q).realize M v ↔ p.realize M v ∨ q.realize M v := by
  classical
  change (¬ (¬ p.realize M v ∧ ¬ q.realize M v)) ↔ _
  constructor
  · intro h
    by_cases hp : p.realize M v
    · exact Or.inl hp
    · exact Or.inr (Classical.byContradiction fun hq => h ⟨hp, hq⟩)
  · rintro (hp | hq) ⟨hnp, hnq⟩
    · exact hnp hp
    · exact hnq hq

private theorem realize_imp {D} (M : Structure D) v p q :
    (Formula.imp p q).realize M v ↔ (p.realize M v → q.realize M v) := by
  classical
  simp [Formula.imp, Formula.realize]

private theorem realize_iff {D} (M : Structure D) v p q :
    (Formula.iff p q).realize M v ↔ (p.realize M v ↔ q.realize M v) := by
  rw [Formula.iff, Formula.realize, realize_imp, realize_imp]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private theorem realize_all {D} (M : Structure D) v i p :
    (Formula.all i p).realize M v ↔ ∀ x, p.realize M (assign v i x) := by
  classical
  simp [Formula.all, Formula.realize]

private def slot (i : Nat) : Nat := 2 * i + 1

/-- Bound variables of a schema instance use odd slots. Its free variables
can be redirected to the even slots bound by the surrounding axiom. -/
private def embed (ρ : Nat → Nat) : Formula → Formula
  | .equal i j => .equal (ρ i) (ρ j)
  | .part i j => .part (ρ i) (ρ j)
  | .labels i j => .labels (ρ i) (ρ j)
  | .pair i j k => .pair (ρ i) (ρ j) (ρ k)
  | .neg p => .neg (embed ρ p)
  | .conj p q => .conj (embed ρ p) (embed ρ q)
  | .ex i p => .ex (slot i) (embed (assign ρ i (slot i)) p)

private theorem embed_correct {D} (M : Structure D) (p : Formula)
    (ρ : Nat → Nat) (h : ∀ i j, i ≠ j → ρ i ≠ slot j) (v : Nat → D) :
    (embed ρ p).realize M v ↔ p.realize M (v ∘ ρ) := by
  induction p generalizing ρ v with
  | equal | part | labels | pair => exact Iff.rfl
  | neg p ih => exact not_congr (ih ρ h v)
  | conj p q ihp ihq => exact and_congr (ihp ρ h v) (ihq ρ h v)
  | ex i p ih =>
    apply exists_congr
    intro x
    have safe (j k : Nat) (hne : j ≠ k) : assign ρ i (slot i) j ≠ slot k := by
      by_cases hj : j = i
      · subst j
        simp only [assign_same]
        unfold slot
        omega
      · rw [assign_other _ _ _ _ hj]
        exact h j k hne
    rw [ih _ safe]
    have he : assign v (slot i) x ∘ assign ρ i (slot i) = assign (v ∘ ρ) i x := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [Function.comp_def]
      · simp [Function.comp_def, assign_other, hj, h j i hj]
    rw [he]

private def schemaOne {D} (M : Structure D) (v : Nat → D) (f : Formula) (x : D) : Prop :=
  f.realize M (assign (v ∘ slot) 0 x)

private def schemaTwo {D} (M : Structure D) (v : Nat → D) (f : Formula) (x y : D) : Prop :=
  f.realize M (assign (assign (v ∘ slot) 0 x) 1 y)

private def plugOne (f : Formula) (i : Nat) : Formula := embed (assign slot 0 (2*i)) f
private def plugTwo (f : Formula) (i j : Nat) : Formula :=
  embed (assign (assign slot 0 (2*i)) 1 (2*j)) f

private theorem realize_plugOne {D} (M : Structure D) v f i :
    (plugOne f i).realize M v ↔ schemaOne M v f (v (2*i)) := by
  unfold plugOne schemaOne
  rw [embed_correct]
  · apply iff_of_eq
    apply congrArg (fun w => f.realize M w)
    funext k
    by_cases hk : k = 0 <;> simp [assign, hk]
  · intro k j h
    unfold assign slot
    split <;> omega

private theorem realize_plugTwo {D} (M : Structure D) v f i j :
    (plugTwo f i j).realize M v ↔ schemaTwo M v f (v (2*i)) (v (2*j)) := by
  unfold plugTwo schemaTwo
  rw [embed_correct]
  · apply iff_of_eq
    apply congrArg (fun w => f.realize M w)
    funext k
    by_cases h0 : k = 0 <;> by_cases h1 : k = 1 <;> simp [assign, h0, h1]
  · intro k l h
    unfold assign slot
    split <;> (try split) <;> omega

private theorem slot_assign {D} (v : Nat → D) i x (hi : i % 2 = 0) :
    assign v i x ∘ slot = v ∘ slot := by
  funext j
  apply assign_other
  unfold slot
  omega

private theorem schemaOne_assign {D} (M : Structure D) (v : Nat → D) f i x a (hi : i % 2 = 0) :
    schemaOne M (assign v i x) f a ↔ schemaOne M v f a := by
  simp only [schemaOne, slot_assign _ _ _ hi]

private theorem schemaTwo_assign {D} (M : Structure D) (v : Nat → D) f i x a b (hi : i % 2 = 0) :
    schemaTwo M (assign v i x) f a b ↔ schemaTwo M v f a b := by
  simp only [schemaTwo, slot_assign _ _ _ hi]

private theorem exists_tags_succ {D : Type _} {n : Nat} {P : (Fin (n + 1) → D) → Prop} :
    (∃ f, P f) ↔ ∃ (a : D) (f : Fin n → D), P (Fin.cases a f) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, fun i => f i.succ, ?_⟩
    have e : Fin.cases (f 0) (fun i => f i.succ) = f :=
      funext (Fin.cases rfl (fun _ => rfl))
    exact e.symm ▸ hf
  · rintro ⟨a, f, h⟩
    exact ⟨Fin.cases a f, h⟩

private theorem exists_tags_zero {D : Type _} {P : (Fin 0 → D) → Prop} :
    (∃ f, P f) ↔ P (fun i => Fin.elim0 i) := by
  constructor
  · rintro ⟨f, h⟩
    have hf : f = (fun i => Fin.elim0 i) := funext fun i => Fin.elim0 i
    rwa [hf] at h
  · exact fun h => ⟨_, h⟩

private theorem exists_instruction {D : Type _} {P : Instruction D → Prop} :
    (∃ ins, P ins) ↔
      (∃ a b, P (.equal a b)) ∨ (∃ a b, P (.part a b)) ∨
      (∃ a b, P (.labels a b)) ∨ (∃ a b c, P (.pair a b c)) ∨
      (∃ j, P (.neg j)) ∨ (∃ j h, P (.conj j h)) ∨ (∃ v j, P (.ex v j)) := by
  constructor
  · rintro ⟨ins, h⟩
    cases ins with
    | equal a b => exact .inl ⟨a, b, h⟩
    | part a b => exact .inr (.inl ⟨a, b, h⟩)
    | labels a b => exact .inr (.inr (.inl ⟨a, b, h⟩))
    | pair a b c => exact .inr (.inr (.inr (.inl ⟨a, b, c, h⟩)))
    | neg j => exact .inr (.inr (.inr (.inr (.inl ⟨j, h⟩))))
    | conj j k => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨j, k, h⟩)))))
    | ex v j => exact .inr (.inr (.inr (.inr (.inr (.inr ⟨v, j, h⟩)))))
  · rintro (⟨a,b,h⟩ | ⟨a,b,h⟩ | ⟨a,b,h⟩ | ⟨a,b,c,h⟩ | ⟨j,h⟩ | ⟨j,k,h⟩ | ⟨v,j,h⟩)
    · exact ⟨.equal a b, h⟩
    · exact ⟨.part a b, h⟩
    · exact ⟨.labels a b, h⟩
    · exact ⟨.pair a b c, h⟩
    · exact ⟨.neg j, h⟩
    · exact ⟨.conj j k, h⟩
    · exact ⟨.ex v j, h⟩

private theorem forall_instruction {D : Type _} {P : Instruction D → Prop} :
    (∀ ins, P ins) ↔
      (∀ a b, P (.equal a b)) ∧ (∀ a b, P (.part a b)) ∧
      (∀ a b, P (.labels a b)) ∧ (∀ a b c, P (.pair a b c)) ∧
      (∀ j, P (.neg j)) ∧ (∀ j h, P (.conj j h)) ∧ (∀ v j, P (.ex v j)) := by
  constructor
  · intro h
    exact ⟨fun _ _ => h _, fun _ _ => h _, fun _ _ => h _, fun _ _ _ => h _,
      fun _ => h _, fun _ _ => h _, fun _ _ => h _⟩
  · rintro ⟨he, hp, hl, hpair, hn, hc, hx⟩ ins
    cases ins
    · exact he _ _
    · exact hp _ _
    · exact hl _ _
    · exact hpair _ _ _
    · exact hn _
    · exact hc _ _
    · exact hx _ _

private theorem forall_empty_list {D : Type _} {P : D → Prop} :
    (∀ a ∈ ([] : List D), P a) ↔ True :=
  ⟨fun _ => trivial, fun _ => List.forall_mem_nil P⟩

private theorem forall_fin_zero {P : Fin 0 → Prop} : (∀ i, P i) ↔ True :=
  ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩

private def edRules : Array Name := #[``Structure.EmptyLabelDefinable, ``Structure.FormulaCode, ``Structure.TruthTable, ``Structure.InstructionCode,
  ``Structure.EvalInstruction, ``Structure.EvalStep, ``Instruction.tag, ``Instruction.arguments,
  ``Instruction.positions, ``Instruction.references, ``Structure.FixedTuple, ``exists_tags_succ,
  ``exists_tags_zero, ``exists_instruction, ``forall_instruction, ``Fin.forall_fin_succ,
  ``Fin.forall_fin_one, ``forall_fin_zero, ``List.forall_mem_cons, ``forall_empty_list, ``and_true,
  ``true_and, ``Fin.cases_zero, ``Fin.cases_succ]

/-- Retain derived connectives while checking the expanded ED quotation. -/
private inductive QuoteCode where
  | equal (i j : Nat)
  | part (i j : Nat)
  | labels (i j : Nat)
  | pair (i j k : Nat)
  | neg (p : QuoteCode)
  | conj (p q : QuoteCode)
  | disj (p q : QuoteCode)
  | imp (p q : QuoteCode)
  | iff (p q : QuoteCode)
  | all (i : Nat) (p : QuoteCode)
  | ex (i : Nat) (p : QuoteCode)

private def QuoteCode.compile : QuoteCode → Formula
  | .equal i j => .equal i j
  | .part i j => .part i j
  | .labels i j => .labels i j
  | .pair i j k => .pair i j k
  | .neg p => .neg p.compile
  | .conj p q => .conj p.compile q.compile
  | .disj p q => Formula.disj p.compile q.compile
  | .imp p q => Formula.imp p.compile q.compile
  | .iff p q => Formula.iff p.compile q.compile
  | .all i p => Formula.all i p.compile
  | .ex i p => .ex i p.compile

private def QuoteCode.eval {D} (M : Structure D) (v : Nat → D) : QuoteCode → Prop
  | .equal i j => v i = v j
  | .part i j => M.part (v i) (v j)
  | .labels i j => M.labels (v i) (v j)
  | .pair i j k => M.pair (v i) (v j) (v k)
  | .neg p => ¬ p.eval M v
  | .conj p q => p.eval M v ∧ q.eval M v
  | .disj p q => p.eval M v ∨ q.eval M v
  | .imp p q => p.eval M v → q.eval M v
  | .iff p q => p.eval M v ↔ q.eval M v
  | .all i p => ∀ x, p.eval M (assign v i x)
  | .ex i p => ∃ x, p.eval M (assign v i x)

private theorem QuoteCode.correct {D} (M : Structure D) (v : Nat → D) (code : QuoteCode) :
    code.compile.realize M v ↔ code.eval M v := by
  induction code generalizing v with
  | equal | part | labels | pair => exact Iff.rfl
  | neg p ih => exact not_congr (ih v)
  | conj p q hp hq => exact and_congr (hp v) (hq v)
  | disj p q hp hq => exact (realize_disj ..).trans (or_congr (hp v) (hq v))
  | imp p q hp hq => exact (realize_imp ..).trans (imp_congr (hp v) (hq v))
  | iff p q hp hq => exact (realize_iff ..).trans (iff_congr (hp v) (hq v))
  | all i p ih => exact (realize_all ..).trans (forall_congr' fun x => ih (assign v i x))
  | ex i p ih => exact exists_congr fun x => ih (assign v i x)

private partial def quoteAxiom (expanded : Bool) (dom : Expr) (bound : Array Expr) (p : Expr) : MetaM Expr := do
  let p ← instantiateMVars p.headBeta
  let args := p.getAppArgs
  let ctorName (n : Name) := if expanded then Name.str ``QuoteCode n.getString! else n
  let relation (ctor : Name) (vars : Array Expr) : MetaM Expr := do
    let indices ← vars.mapM fun x => do
      let x ← whnf x
      let some i := bound.idxOf? x | throwError "expected a bound object variable, got {x}"
      pure (mkNatLit (2*i))
    return mkAppN (mkConst (ctorName ctor)) indices
  let unary (ctor : Name) (q : Expr) : MetaM Expr :=
    return mkApp (mkConst (ctorName ctor)) (← quoteAxiom expanded dom bound q)
  let binary (ctor : Name) (q r : Expr) : MetaM Expr :=
    return mkApp2 (mkConst (ctorName ctor)) (← quoteAxiom expanded dom bound q) (← quoteAxiom expanded dom bound r)
  let quantify (ctor : Name) (body : Expr → Expr) : MetaM Expr := do
    let code ← withLocalDeclD `object dom fun x => quoteAxiom expanded dom (bound.push x) (body x)
    return mkApp2 (mkConst (ctorName ctor)) (mkNatLit (2*bound.size)) code
  match p.getAppFn.constName? with
  | some ``schemaOne =>
    let some i := bound.idxOf? args[4]! | throwError "expected a bound schema input"
    return mkApp2 (mkConst ``plugOne) args[3]! (mkNatLit i)
  | some ``schemaTwo =>
    let some i := bound.idxOf? args[4]! | throwError "expected a bound schema input"
    let some j := bound.idxOf? args[5]! | throwError "expected a bound schema input"
    return mkApp3 (mkConst ``plugTwo) args[3]! (mkNatLit i) (mkNatLit j)
  | some ``Eq => return ← relation ``Formula.equal (args.extract 1 3)
  | some ``LanguageStructure.part => return ← relation ``Formula.part (args.extract 2 4)
  | some ``LanguageStructure.labels => return ← relation ``Formula.labels (args.extract 2 4)
  | some ``Structure.pair => return ← relation ``Formula.pair (args.extract 2 5)
  | some ``And => return ← binary ``Formula.conj args[0]! args[1]!
  | some ``Or => return ← binary ``Formula.disj args[0]! args[1]!
  | some ``Iff => return ← binary ``Formula.iff args[0]! args[1]!
  | some ``Not => return ← unary ``Formula.neg args[0]!
  | some ``Exists =>
    unless ← isDefEq dom args[0]! do
      throwError "expected quantification over objects, got {p}"
    return ← quantify ``Formula.ex (mkApp args[1]!)
  | _ => pure ()
  if let .forallE _ ty body _ := p then
    if ← isDefEq ty dom then return ← quantify ``Formula.all body.instantiate1
    if !body.hasLooseBVars then return ← binary ``Formula.imp ty body
  if let some q ← unfoldDefinition? p then
    return ← quoteAxiom expanded dom bound q
  throwError "unsupported first-order expression {p}"

private def normalizeED (p : Expr) : MetaM Simp.Result := do
  let rules ← edRules.foldlM (init := ({} : SimpTheorems)) fun rules name => do
    match ← getConstInfo name with
    | .thmInfo _ => rules.addConst name
    | _ => rules.addDeclToUnfold name
  let ctx ← Simp.mkContext (config := { maxSteps := 2000000 }) (simpTheorems := #[rules])
  pure (← Meta.simp p ctx).1

elab "quote_paired_axiom" ed:("ed")? : tactic => withMainContext do
  let target ← (← getMainGoal).getType
  let .lam _ ty body _ := target.getAppArgs.back!
    | throwError "expected a subtype of paired formulas"
  let code ← withLocalDeclD `f ty fun f =>
    forallTelescope (body.instantiate1 f) fun xs p => do
      let dom := xs[0]!
      let rhs := p.getAppArgs[1]!
      let rhs ← if ed.isSome then pure (← normalizeED rhs).expr else pure rhs
      let code ← quoteAxiom ed.isSome dom #[] rhs
      pure (if ed.isSome then mkApp (mkConst ``QuoteCode.compile) code else code)
  let syntaxCode ← Term.exprToSyntax code
  evalTactic (← `(tactic| refine ⟨$syntaxCode, ?_⟩))
  evalTactic (← `(tactic| intro D M v))
  if ed.isSome then
    evalTactic (← `(tactic| rw [QuoteCode.correct]))
    withMainContext do
      let goal ← getMainGoal
      let rhs := (← goal.getType).getAppArgs[1]!
      let normalized ← normalizeED rhs
      let proof ← mkAppM ``iff_of_eq #[← mkEqSymm (← normalized.getProof)]
      goal.assign proof
      replaceMainGoal []
  else
    evalTactic (← `(tactic|
      simp (disch := decide) only [realize_disj, realize_imp, realize_iff, realize_all, Formula.realize,
        realize_plugOne, realize_plugTwo, schemaOne_assign, schemaTwo_assign]
      <;> simp only [assign, Nat.reduceMul, Nat.reduceBEq, Nat.reduceEqDiff, eq_self, if_true, if_false]))
  unless (← getGoals).isEmpty do
    evalTactic (← `(tactic| exact Iff.rfl))

/-- Quote a predicate with parameters in valuation slots 0, 2, … . -/
elab "quote_paired_open " n:num : tactic => withMainContext do
  let target ← (← getMainGoal).getType
  let .lam _ ty body _ := target.getAppArgs.back!
    | throwError "expected a subtype of paired formulas"
  let code ← withLocalDeclD `f ty fun f =>
    forallTelescope (body.instantiate1 f) fun xs p => do
      let rhs ← normalizeED p.getAppArgs[1]!
      let bound := (Array.range n.getNat).map fun i => mkApp xs[2]! (mkNatLit (2*i))
      let code ← quoteAxiom true xs[0]! bound rhs.expr
      pure (mkApp (mkConst ``QuoteCode.compile) code)
  let syntaxCode ← Term.exprToSyntax code
  evalTactic (← `(tactic| refine ⟨$syntaxCode, ?_⟩))
  evalTactic (← `(tactic| intro D M v; rw [QuoteCode.correct]))
  withMainContext do
    let goal ← getMainGoal
    let normalized ← normalizeED (← goal.getType).getAppArgs[1]!
    let proof ← mkAppM ``iff_of_eq #[← mkEqSymm (← normalized.getProof)]
    goal.assign proof
    replaceMainGoal []

universe u

private def Quoted (P : ∀ {D : Type u}, Structure D → Prop) :=
  {f : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D), f.realize M v ↔ P M}

private def partRefl : Quoted.{u} (fun M => ∀ x, M.part x x) := by
  unfold Quoted
  quote_paired_axiom

private def partAntisymm : Quoted.{u} (fun M => ∀ x y, M.part x y → M.part y x → x = y) := by
  unfold Quoted
  quote_paired_axiom

private def partTrans : Quoted.{u} (fun M => ∀ x y z, M.part x y → M.part y z → M.part x z) := by
  unfold Quoted
  quote_paired_axiom

private def supplementation : Quoted.{u} (fun M => ∀ x y, ¬ M.part x y →
    ∃ z, M.part z x ∧ ¬ ∃ w, M.part w z ∧ M.part w y) := by
  unfold Quoted
  quote_paired_axiom

private def atomicity : Quoted.{u} (fun M => ∀ x, ∃ a, M.toLanguageStructure.AtomicPart a x) := by
  unfold Quoted
  quote_paired_axiom

private def labelIdentity : Quoted.{u} (fun M => ∀ a b X Y, M.labels a X → M.labels b Y → (a = b ↔ X = Y)) := by
  unfold Quoted
  quote_paired_axiom

private def atomicLabels : Quoted.{u} (fun M => ∀ a X, M.labels a X → M.toLanguageStructure.Atom a) := by
  unfold Quoted
  quote_paired_axiom

private def uniqueEmpty : Quoted.{u} (fun M => ∀ a X, M.labels a X → ∃! e, M.toLanguageStructure.Empty e ∧ M.part e X) := by
  unfold Quoted
  quote_paired_axiom

private def rawIrreflexive : Quoted.{u} (fun M => ∀ a, ¬ M.toLanguageStructure.Step a a) := by
  unfold Quoted
  quote_paired_axiom

private def foundation : Quoted.{u} (fun M => ∀ Z, (∀ a, M.toLanguageStructure.AtomicPart a Z → M.IsType a) →
    ∃! r, M.toLanguageStructure.AtomicPart r Z ∧ ∀ a, M.toLanguageStructure.AtomicPart a Z → a ≠ r → M.toLanguageStructure.Below r a) := by
  unfold Quoted
  quote_paired_axiom

private def infinity : Quoted.{u} (fun M => ∃ e, M.toLanguageStructure.Limit e) := by
  unfold Quoted
  quote_paired_axiom

private def restriction : Quoted.{u} (fun M => ∀ c, M.toLanguageStructure.Empty c → M.InSet c ∨ ∃ a b, M.pair a b c) := by
  unfold Quoted
  quote_paired_axiom

private def pairFunctional : Quoted.{u} (fun M => ∀ a b c d, M.pair a b c → M.pair a b d → c = d) := by
  unfold Quoted
  quote_paired_axiom

private def pairIdentity : Quoted.{u} (fun M => ∀ a b c d p q, M.pair a b p → M.pair c d q → (p = q ↔ a = c ∧ b = d)) := by
  unfold Quoted
  quote_paired_axiom

private def pairAtomicity : Quoted.{u} (fun M => ∀ a b c, M.pair a b c → M.toLanguageStructure.Atom a ∧ M.toLanguageStructure.Atom b ∧ M.toLanguageStructure.Atom c) := by
  unfold Quoted
  quote_paired_axiom

private def pairExclusion : Quoted.{u} (fun M => ∀ a b c, M.pair a b c → ¬ M.InSet c) := by
  unfold Quoted
  quote_paired_axiom

private def pairTotality : Quoted.{u} (fun M => ∀ a b, M.toLanguageStructure.Atom a → M.toLanguageStructure.Atom b → ∃ c, M.pair a b c) := by
  unfold Quoted
  quote_paired_axiom

private def atomicComprehension (f : Formula) :
    {g : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      g.realize M v ↔ (∃ a, M.toLanguageStructure.Atom a ∧ schemaOne M v f a) →
    ∃ Z, M.toLanguageStructure.Fusion (fun a => schemaOne M v f a) Z} := by
  quote_paired_axiom

private def successor (f : Formula) :
    {g : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      g.realize M v ↔ (∃ e, M.toLanguageStructure.Empty e ∧ ∀ x, schemaOne M v f x → M.toLanguageStructure.HasType x e) →
    ∃ Y, M.toLanguageStructure.Labeled Y ∧ M.toLanguageStructure.Extension (fun x => schemaOne M v f x) Y} := by
  quote_paired_axiom

private def limit (f : Formula) :
    {g : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      g.realize M v ↔ ∀ e, M.toLanguageStructure.Empty e →
    (∃ x, schemaOne M v f x) →
    (∀ x, schemaOne M v f x → ∃ b, M.toLanguageStructure.HasType x b ∧ M.toLanguageStructure.Below b e) →
    (∀ a, M.toLanguageStructure.Below a e → ∃ x b, schemaOne M v f x ∧ M.toLanguageStructure.HasType x b ∧
      M.toLanguageStructure.Below a b ∧ M.toLanguageStructure.Below b e) →
    ∃ Y, M.toLanguageStructure.HasType Y e ∧ M.toLanguageStructure.Extension (fun x => schemaOne M v f x) Y} := by
  quote_paired_axiom

private def size (f : Formula) :
    {g : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      g.realize M v ↔ ∀ X, M.toLanguageStructure.Labeled X →
    (∀ x, M.toLanguageStructure.Member x X → ∃! e, M.IsType e ∧ schemaTwo M v f x e) →
    ∃ b, M.IsType b ∧ ∀ x e, M.toLanguageStructure.Member x X → M.IsType e →
      schemaTwo M v f x e → M.toLanguageStructure.Below e b} := by
  quote_paired_axiom

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private def emptyLabelDefinability : Quoted.{u}
    (fun M => ∀ X, M.toLanguageStructure.Labeled X → M.EmptyLabelDefinable X) := by
  unfold Quoted
  quote_paired_axiom ed


private def Formula.nextVariable : Formula → Nat
  | .equal i j | .part i j | .labels i j => max i j + 1
  | .pair i j k => max (max i j) k + 1
  | .neg p => p.nextVariable
  | .conj p q => max p.nextVariable q.nextVariable
  | .ex i p => max (i + 1) p.nextVariable

private theorem Formula.free_lt_next {i : Nat} {p : Formula} (h : p.Free i) :
    i < p.nextVariable := by
  induction p with
  | equal a b | part a b | labels a b =>
    rcases h with rfl | rfl
    · exact Nat.lt_succ_of_le (Nat.le_max_left ..)
    · exact Nat.lt_succ_of_le (Nat.le_max_right ..)
  | pair a b c =>
    rcases h with rfl | rfl | rfl
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..))
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..))
    · exact Nat.lt_succ_of_le (Nat.le_max_right ..)
  | neg p ih => exact ih h
  | conj p q hp hq =>
    exact h.elim (fun h => Nat.lt_of_lt_of_le (hp h) (Nat.le_max_left ..))
      (fun h => Nat.lt_of_lt_of_le (hq h) (Nat.le_max_right ..))
  | ex a p ih => exact Nat.lt_of_lt_of_le (ih h.2) (Nat.le_max_right ..)

private def Formula.closeBelow (f : Formula) : Nat → Formula
  | 0 => f
  | n + 1 => Formula.all n (f.closeBelow n)

private theorem Formula.free_closeBelow {f : Formula} {i n : Nat}
    (h : (f.closeBelow n).Free i) : n ≤ i ∧ f.Free i := by
  induction n with
  | zero => exact ⟨Nat.zero_le _, h⟩
  | succ n ih =>
    change i ≠ n ∧ (f.closeBelow n).Free i at h
    obtain ⟨hle, hf⟩ := ih h.2
    exact ⟨by omega, hf⟩

private def Formula.close (f : Formula) : Formula := f.closeBelow f.nextVariable

private theorem Formula.close_closed (f : Formula) (i : Nat) : ¬ f.close.Free i :=
  fun h => let ⟨hle, hf⟩ := f.free_closeBelow h
           (Nat.not_lt_of_ge hle) (Formula.free_lt_next hf)

private theorem Formula.realize_closeBelow {D : Type u} (M : Structure D) (f : Formula) (n : Nat) :
    (∀ v, (f.closeBelow n).realize M v) ↔ ∀ v, f.realize M v := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [← ih]
    constructor
    · intro h v
      have hv : assign v n (v n) = v := by
        funext k
        by_cases e : k = n <;> simp [assign, e]
      exact hv ▸ (realize_all M v n _).mp (h v) (v n)
    · intro h v
      exact (realize_all M v n _).mpr fun x => h (assign v n x)

private theorem Formula.realize_close {D : Type u} (M : Structure D) (f : Formula) :
    (∀ v, f.close.realize M v) ↔ ∀ v, f.realize M v :=
  Formula.realize_closeBelow M f f.nextVariable

/-- The first-order axiom sentences of the paired theory. Schema parameters
are universally closed after capture-free substitution into each template. -/
inductive BaseAxiom : Formula → Prop
  | partRefl : BaseAxiom ((Mereology.Paired.partRefl.{0}).val.close)
  | partAntisymm : BaseAxiom ((Mereology.Paired.partAntisymm.{0}).val.close)
  | partTrans : BaseAxiom ((Mereology.Paired.partTrans.{0}).val.close)
  | supplementation : BaseAxiom ((Mereology.Paired.supplementation.{0}).val.close)
  | atomicity : BaseAxiom ((Mereology.Paired.atomicity.{0}).val.close)
  | labelIdentity : BaseAxiom ((Mereology.Paired.labelIdentity.{0}).val.close)
  | atomicLabels : BaseAxiom ((Mereology.Paired.atomicLabels.{0}).val.close)
  | uniqueEmpty : BaseAxiom ((Mereology.Paired.uniqueEmpty.{0}).val.close)
  | rawIrreflexive : BaseAxiom ((Mereology.Paired.rawIrreflexive.{0}).val.close)
  | foundation : BaseAxiom ((Mereology.Paired.foundation.{0}).val.close)
  | infinity : BaseAxiom ((Mereology.Paired.infinity.{0}).val.close)
  | restriction : BaseAxiom ((Mereology.Paired.restriction.{0}).val.close)
  | pairFunctional : BaseAxiom ((Mereology.Paired.pairFunctional.{0}).val.close)
  | pairIdentity : BaseAxiom ((Mereology.Paired.pairIdentity.{0}).val.close)
  | pairAtomicity : BaseAxiom ((Mereology.Paired.pairAtomicity.{0}).val.close)
  | pairExclusion : BaseAxiom ((Mereology.Paired.pairExclusion.{0}).val.close)
  | pairTotality : BaseAxiom ((Mereology.Paired.pairTotality.{0}).val.close)
  | atomicComprehension (f : Formula) : BaseAxiom ((Mereology.Paired.atomicComprehension.{0} f).val.close)
  | successor (f : Formula) : BaseAxiom ((Mereology.Paired.successor.{0} f).val.close)
  | limit (f : Formula) : BaseAxiom ((Mereology.Paired.limit.{0} f).val.close)
  | size (f : Formula) : BaseAxiom ((Mereology.Paired.size.{0} f).val.close)


theorem BaseAxiom.closed {p : Formula} (h : BaseAxiom p) (i : Nat) : ¬ p.Free i := by
  cases h <;> exact Formula.close_closed _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem BaseTheory.realize_base_axiom {D : Type u} {M : Structure D} (T : BaseTheory M)
    {p : Formula} (h : BaseAxiom p) (v : Nat → D) : p.realize M v := by
  cases h with
  | partRefl =>
    exact (Formula.realize_close M (Mereology.Paired.partRefl.{u}).val).mpr
      (fun w => (Mereology.Paired.partRefl.{u}).property D M w |>.mpr (@T.partRefl)) v
  | partAntisymm =>
    exact (Formula.realize_close M (Mereology.Paired.partAntisymm.{u}).val).mpr
      (fun w => (Mereology.Paired.partAntisymm.{u}).property D M w |>.mpr (@T.partAntisymm)) v
  | partTrans =>
    exact (Formula.realize_close M (Mereology.Paired.partTrans.{u}).val).mpr
      (fun w => (Mereology.Paired.partTrans.{u}).property D M w |>.mpr (@T.partTrans)) v
  | supplementation =>
    exact (Formula.realize_close M (Mereology.Paired.supplementation.{u}).val).mpr
      (fun w => (Mereology.Paired.supplementation.{u}).property D M w |>.mpr (@T.supplementation)) v
  | atomicity =>
    exact (Formula.realize_close M (Mereology.Paired.atomicity.{u}).val).mpr
      (fun w => (Mereology.Paired.atomicity.{u}).property D M w |>.mpr (@T.atomicity)) v
  | labelIdentity =>
    exact (Formula.realize_close M (Mereology.Paired.labelIdentity.{u}).val).mpr
      (fun w => (Mereology.Paired.labelIdentity.{u}).property D M w |>.mpr (@T.labelIdentity)) v
  | atomicLabels =>
    exact (Formula.realize_close M (Mereology.Paired.atomicLabels.{u}).val).mpr
      (fun w => (Mereology.Paired.atomicLabels.{u}).property D M w |>.mpr (@T.atomicLabels)) v
  | uniqueEmpty =>
    exact (Formula.realize_close M (Mereology.Paired.uniqueEmpty.{u}).val).mpr
      (fun w => (Mereology.Paired.uniqueEmpty.{u}).property D M w |>.mpr (@T.uniqueEmpty)) v
  | rawIrreflexive =>
    exact (Formula.realize_close M (Mereology.Paired.rawIrreflexive.{u}).val).mpr
      (fun w => (Mereology.Paired.rawIrreflexive.{u}).property D M w |>.mpr (@T.rawIrreflexive)) v
  | foundation =>
    exact (Formula.realize_close M (Mereology.Paired.foundation.{u}).val).mpr
      (fun w => (Mereology.Paired.foundation.{u}).property D M w |>.mpr (@T.foundation)) v
  | infinity =>
    exact (Formula.realize_close M (Mereology.Paired.infinity.{u}).val).mpr
      (fun w => (Mereology.Paired.infinity.{u}).property D M w |>.mpr (@T.infinity)) v
  | restriction =>
    exact (Formula.realize_close M (Mereology.Paired.restriction.{u}).val).mpr
      (fun w => (Mereology.Paired.restriction.{u}).property D M w |>.mpr (@T.restriction)) v
  | pairFunctional =>
    exact (Formula.realize_close M (Mereology.Paired.pairFunctional.{u}).val).mpr
      (fun w => (Mereology.Paired.pairFunctional.{u}).property D M w |>.mpr (@T.pairFunctional)) v
  | pairIdentity =>
    exact (Formula.realize_close M (Mereology.Paired.pairIdentity.{u}).val).mpr
      (fun w => (Mereology.Paired.pairIdentity.{u}).property D M w |>.mpr (@T.pairIdentity)) v
  | pairAtomicity =>
    exact (Formula.realize_close M (Mereology.Paired.pairAtomicity.{u}).val).mpr
      (fun w => (Mereology.Paired.pairAtomicity.{u}).property D M w |>.mpr (@T.pairAtomicity)) v
  | pairExclusion =>
    exact (Formula.realize_close M (Mereology.Paired.pairExclusion.{u}).val).mpr
      (fun w => (Mereology.Paired.pairExclusion.{u}).property D M w |>.mpr (@T.pairExclusion)) v
  | pairTotality =>
    exact (Formula.realize_close M (Mereology.Paired.pairTotality.{u}).val).mpr
      (fun w => (Mereology.Paired.pairTotality.{u}).property D M w |>.mpr (@T.pairTotality)) v
  | atomicComprehension f =>
    exact (Formula.realize_close M (Mereology.Paired.atomicComprehension.{u} f).val).mpr
      (fun w => (Mereology.Paired.atomicComprehension.{u} f).property D M w |>.mpr (T.atomicComprehension f (w ∘ slot))) v
  | successor f =>
    exact (Formula.realize_close M (Mereology.Paired.successor.{u} f).val).mpr
      (fun w => (Mereology.Paired.successor.{u} f).property D M w |>.mpr (T.successor f (w ∘ slot))) v
  | limit f =>
    exact (Formula.realize_close M (Mereology.Paired.limit.{u} f).val).mpr
      (fun w => (Mereology.Paired.limit.{u} f).property D M w |>.mpr (T.limit f (w ∘ slot))) v
  | size f =>
    exact (Formula.realize_close M (Mereology.Paired.size.{u} f).val).mpr
      (fun w => (Mereology.Paired.size.{u} f).property D M w |>.mpr (T.size f (w ∘ slot))) v


set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- Recover the paired base theory from realization of its exact sentence
presentation. The schema instances recover arbitrary parameter valuations. -/
theorem baseTheory_of_realize_axioms {D : Type u} {M : Structure D}
    (hne : Nonempty D) (h : ∀ p, BaseAxiom p → ∀ v, p.realize M v) : BaseTheory M := by
  let v : Nat → D := fun _ => Classical.choice hne
  have realized {P : ∀ {D : Type u}, Structure D → Prop} (q : Quoted P)
      (hq : BaseAxiom q.val.close) : P M :=
    (q.property D M v).mp ((Formula.realize_close M q.val).mp (h _ hq) v)
  have valuation (w : Nat → D) : ∃ v : Nat → D, v ∘ slot = w := by
    refine ⟨fun i => w (i / 2), ?_⟩
    funext i
    change w ((2 * i + 1) / 2) = w i
    congr 1
    omega
  refine {
    inhabited := hne
    partRefl := realized (Mereology.Paired.partRefl.{u}) .partRefl
    partAntisymm := fun {x y} => realized (Mereology.Paired.partAntisymm.{u}) .partAntisymm x y
    partTrans := fun {x y z} => realized (Mereology.Paired.partTrans.{u}) .partTrans x y z
    supplementation := fun {x y} => realized (Mereology.Paired.supplementation.{u}) .supplementation x y
    atomicity := realized (Mereology.Paired.atomicity.{u}) .atomicity
    labelIdentity := fun {a b X Y} => realized (Mereology.Paired.labelIdentity.{u}) .labelIdentity a b X Y
    atomicLabels := fun {a X} => realized (Mereology.Paired.atomicLabels.{u}) .atomicLabels a X
    uniqueEmpty := fun {a X} => realized (Mereology.Paired.uniqueEmpty.{u}) .uniqueEmpty a X
    rawIrreflexive := realized (Mereology.Paired.rawIrreflexive.{u}) .rawIrreflexive
    foundation := realized (Mereology.Paired.foundation.{u}) .foundation
    infinity := realized (Mereology.Paired.infinity.{u}) .infinity
    restriction := realized (Mereology.Paired.restriction.{u}) .restriction
    pairFunctional := fun {a b c d} => realized (Mereology.Paired.pairFunctional.{u}) .pairFunctional a b c d
    pairIdentity := fun {a b c d p q} => realized (Mereology.Paired.pairIdentity.{u}) .pairIdentity a b c d p q
    pairAtomicity := fun {a b c} => realized (Mereology.Paired.pairAtomicity.{u}) .pairAtomicity a b c
    pairExclusion := fun {a b c} => realized (Mereology.Paired.pairExclusion.{u}) .pairExclusion a b c
    pairTotality := fun {a b} => realized (Mereology.Paired.pairTotality.{u}) .pairTotality a b
    atomicComprehension := ?_
    successor := ?_
    limit := ?_
    size := ?_
  }
  · intro f w
    obtain ⟨v', rfl⟩ := valuation w
    let q := Mereology.Paired.atomicComprehension.{u} f
    exact (q.property D M v').mp ((Formula.realize_close M q.val).mp (h _ (.atomicComprehension f)) v')
  · intro f w
    obtain ⟨v', rfl⟩ := valuation w
    let q := Mereology.Paired.successor.{u} f
    exact (q.property D M v').mp ((Formula.realize_close M q.val).mp (h _ (.successor f)) v')
  · intro f w
    obtain ⟨v', rfl⟩ := valuation w
    let q := Mereology.Paired.limit.{u} f
    exact (q.property D M v').mp ((Formula.realize_close M q.val).mp (h _ (.limit f)) v')
  · intro f w
    obtain ⟨v', rfl⟩ := valuation w
    let q := Mereology.Paired.size.{u} f
    exact (q.property D M v').mp ((Formula.realize_close M q.val).mp (h _ (.size f)) v')

inductive Axiom : Formula → Prop
  | partRefl : Axiom ((Mereology.Paired.partRefl.{0}).val.close)
  | partAntisymm : Axiom ((Mereology.Paired.partAntisymm.{0}).val.close)
  | partTrans : Axiom ((Mereology.Paired.partTrans.{0}).val.close)
  | supplementation : Axiom ((Mereology.Paired.supplementation.{0}).val.close)
  | atomicity : Axiom ((Mereology.Paired.atomicity.{0}).val.close)
  | labelIdentity : Axiom ((Mereology.Paired.labelIdentity.{0}).val.close)
  | atomicLabels : Axiom ((Mereology.Paired.atomicLabels.{0}).val.close)
  | uniqueEmpty : Axiom ((Mereology.Paired.uniqueEmpty.{0}).val.close)
  | rawIrreflexive : Axiom ((Mereology.Paired.rawIrreflexive.{0}).val.close)
  | foundation : Axiom ((Mereology.Paired.foundation.{0}).val.close)
  | infinity : Axiom ((Mereology.Paired.infinity.{0}).val.close)
  | restriction : Axiom ((Mereology.Paired.restriction.{0}).val.close)
  | pairFunctional : Axiom ((Mereology.Paired.pairFunctional.{0}).val.close)
  | pairIdentity : Axiom ((Mereology.Paired.pairIdentity.{0}).val.close)
  | pairAtomicity : Axiom ((Mereology.Paired.pairAtomicity.{0}).val.close)
  | pairExclusion : Axiom ((Mereology.Paired.pairExclusion.{0}).val.close)
  | pairTotality : Axiom ((Mereology.Paired.pairTotality.{0}).val.close)
  | emptyLabelDefinability : Axiom ((Mereology.Paired.emptyLabelDefinability.{0}).val.close)
  | atomicComprehension (f : Formula) : Axiom ((Mereology.Paired.atomicComprehension.{0} f).val.close)
  | successor (f : Formula) : Axiom ((Mereology.Paired.successor.{0} f).val.close)
  | limit (f : Formula) : Axiom ((Mereology.Paired.limit.{0} f).val.close)
  | size (f : Formula) : Axiom ((Mereology.Paired.size.{0} f).val.close)

theorem Axiom.closed {p : Formula} (h : Axiom p) (i : Nat) : ¬ p.Free i := by
  cases h <;> exact Formula.close_closed _ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem Theory.realize_axiom {D : Type u} {M : Structure D} (T : Theory M)
    {p : Formula} (h : Axiom p) (v : Nat → D) : p.realize M v := by
  cases h with
  | partRefl => exact T.toBaseTheory.realize_base_axiom (.partRefl) v
  | partAntisymm => exact T.toBaseTheory.realize_base_axiom (.partAntisymm) v
  | partTrans => exact T.toBaseTheory.realize_base_axiom (.partTrans) v
  | supplementation => exact T.toBaseTheory.realize_base_axiom (.supplementation) v
  | atomicity => exact T.toBaseTheory.realize_base_axiom (.atomicity) v
  | labelIdentity => exact T.toBaseTheory.realize_base_axiom (.labelIdentity) v
  | atomicLabels => exact T.toBaseTheory.realize_base_axiom (.atomicLabels) v
  | uniqueEmpty => exact T.toBaseTheory.realize_base_axiom (.uniqueEmpty) v
  | rawIrreflexive => exact T.toBaseTheory.realize_base_axiom (.rawIrreflexive) v
  | foundation => exact T.toBaseTheory.realize_base_axiom (.foundation) v
  | infinity => exact T.toBaseTheory.realize_base_axiom (.infinity) v
  | restriction => exact T.toBaseTheory.realize_base_axiom (.restriction) v
  | pairFunctional => exact T.toBaseTheory.realize_base_axiom (.pairFunctional) v
  | pairIdentity => exact T.toBaseTheory.realize_base_axiom (.pairIdentity) v
  | pairAtomicity => exact T.toBaseTheory.realize_base_axiom (.pairAtomicity) v
  | pairExclusion => exact T.toBaseTheory.realize_base_axiom (.pairExclusion) v
  | pairTotality => exact T.toBaseTheory.realize_base_axiom (.pairTotality) v
  | atomicComprehension f => exact T.toBaseTheory.realize_base_axiom (.atomicComprehension f) v
  | successor f => exact T.toBaseTheory.realize_base_axiom (.successor f) v
  | limit f => exact T.toBaseTheory.realize_base_axiom (.limit f) v
  | size f => exact T.toBaseTheory.realize_base_axiom (.size f) v
  | emptyLabelDefinability =>
    exact (Formula.realize_close M (Mereology.Paired.emptyLabelDefinability.{u}).val).mpr
      (fun w => (Mereology.Paired.emptyLabelDefinability.{u}).property D M w |>.mpr (@T.emptyLabelDefinability)) v
end Mereology.Paired

namespace Mereology.KelleyMorse

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

/-- A Kelley–Morse model with represented global choice yields consistency
of the concrete paired axiom presentation in the paired proof calculus. -/
theorem finite_tree_axiom_consistency (T : KelleyMorse N) (hGC : N.GlobalChoice) :
    Paired.SyntacticallyConsistent Paired.Axiom :=
  T.finite_tree_nonderivability hGC Paired.Axiom fun _ h _ hp v => h.realize_axiom hp v

end Mereology.KelleyMorse
