import Mereology.Core

namespace Mereology

universe u

variable {D : Type u}

def extend (x : D) (v : Fin n → D) : Fin (n + 1) → D := Fin.cases x v

@[simp] theorem extend_zero (x : D) (v : Fin n → D) : extend x v 0 = x :=
  Fin.cases_zero ..

@[simp] theorem extend_succ (x : D) (v : Fin n → D) (i : Fin n) : extend x v i.succ = v i :=
  Fin.cases_succ ..

/-- Terms are free variables in a finite context or fixed model parameters. -/
inductive OpenTerm (D : Type u) (n : Nat) where
  | var : Fin n → OpenTerm D n
  | param : D → OpenTerm D n

namespace OpenTerm

def eval (v : Fin n → D) : OpenTerm D n → D
  | .var i => v i
  | .param a => a

def subst (s : Fin n → OpenTerm D m) : OpenTerm D n → OpenTerm D m
  | .var i => s i
  | .param a => .param a

def lift (s : Fin n → OpenTerm D m) : Fin (n + 1) → OpenTerm D (m + 1) :=
  Fin.cases (.var 0) fun i => (s i).subst (fun j => .var j.succ)

@[simp] theorem eval_subst (t : OpenTerm D n) (s : Fin n → OpenTerm D m) (v : Fin m → D) :
    (t.subst s).eval v = t.eval (fun i => (s i).eval v) := by
  cases t <;> rfl

@[simp] theorem eval_lift (s : Fin n → OpenTerm D m) (v : Fin m → D) (x : D)
    (i : Fin (n + 1)) :
    (lift s i).eval (extend x v) = extend x (fun j => (s j).eval v) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp only [lift, Fin.cases_succ, eval_subst]
    rfl

end OpenTerm

/-- An open formula with a finite variable context. Quantifiers add
their bound variable at coordinate zero. -/
inductive OpenFormula (D : Type u) : Nat → Type u where
  | falsum : OpenFormula D n
  | equal : OpenTerm D n → OpenTerm D n → OpenFormula D n
  | part : OpenTerm D n → OpenTerm D n → OpenFormula D n
  | labels : OpenTerm D n → OpenTerm D n → OpenFormula D n
  | conj : OpenFormula D n → OpenFormula D n → OpenFormula D n
  | disj : OpenFormula D n → OpenFormula D n → OpenFormula D n
  | imp : OpenFormula D n → OpenFormula D n → OpenFormula D n
  | iff : OpenFormula D n → OpenFormula D n → OpenFormula D n
  | neg : OpenFormula D n → OpenFormula D n
  | all : OpenFormula D (n + 1) → OpenFormula D n
  | ex : OpenFormula D (n + 1) → OpenFormula D n

namespace OpenFormula

def eval (M : LanguageStructure D) (v : Fin n → D) : OpenFormula D n → Prop
  | .falsum => False
  | .equal a b => a.eval v = b.eval v
  | .part a b => M.part (a.eval v) (b.eval v)
  | .labels a b => M.labels (a.eval v) (b.eval v)
  | .conj p q => p.eval M v ∧ q.eval M v
  | .disj p q => p.eval M v ∨ q.eval M v
  | .imp p q => p.eval M v → q.eval M v
  | .iff p q => p.eval M v ↔ q.eval M v
  | .neg p => ¬ p.eval M v
  | .all p => ∀ x, p.eval M (extend x v)
  | .ex p => ∃ x, p.eval M (extend x v)

def subst (s : Fin n → OpenTerm D m) : OpenFormula D n → OpenFormula D m
  | .falsum => .falsum
  | .equal a b => .equal (a.subst s) (b.subst s)
  | .part a b => .part (a.subst s) (b.subst s)
  | .labels a b => .labels (a.subst s) (b.subst s)
  | .conj p q => .conj (p.subst s) (q.subst s)
  | .disj p q => .disj (p.subst s) (q.subst s)
  | .imp p q => .imp (p.subst s) (q.subst s)
  | .iff p q => .iff (p.subst s) (q.subst s)
  | .neg p => .neg (p.subst s)
  | .all p => .all (p.subst (OpenTerm.lift s))
  | .ex p => .ex (p.subst (OpenTerm.lift s))

@[simp] theorem eval_subst (p : OpenFormula D n) (s : Fin n → OpenTerm D m)
    (M : LanguageStructure D) (v : Fin m → D) :
    (p.subst s).eval M v ↔ p.eval M (fun i => (s i).eval v) := by
  induction p generalizing m with
  | falsum | equal | part | labels => simp [subst, eval]
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | iff p q hp hq =>
    simp [subst, eval, hp, hq]
  | neg p hp => simp [subst, eval, hp]
  | all p hp | ex p hp =>
    simp [subst, eval, hp]

/-- Read a numbered formula with its free variables interpreted by terms
in the given context. Bound occurrences are rebound when entering a quantifier. -/
def ofNumbered (t : Nat → OpenTerm D n) : Formula → OpenFormula D n
  | .falsum => .falsum
  | .equal i j => .equal (t i) (t j)
  | .part i j => .part (t i) (t j)
  | .labels i j => .labels (t i) (t j)
  | .conj p q => .conj (ofNumbered t p) (ofNumbered t q)
  | .disj p q => .disj (ofNumbered t p) (ofNumbered t q)
  | .imp p q => .imp (ofNumbered t p) (ofNumbered t q)
  | .iff p q => .iff (ofNumbered t p) (ofNumbered t q)
  | .neg p => .neg (ofNumbered t p)
  | .all i p => .all (ofNumbered (assign (fun j => (t j).subst (.var ∘ Fin.succ)) i (.var 0)) p)
  | .ex i p => .ex (ofNumbered (assign (fun j => (t j).subst (.var ∘ Fin.succ)) i (.var 0)) p)

theorem eval_ofNumbered (p : Formula) (t : Nat → OpenTerm D n)
    (M : LanguageStructure D) (v : Fin n → D) :
    (ofNumbered t p).eval M v ↔ p.realize M (fun i => (t i).eval v) := by
  induction p generalizing n with
  | falsum | equal | part | labels => rfl
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | iff p q hp hq =>
    simp only [ofNumbered, eval, Formula.realize, hp, hq]
  | neg p hp => simp only [ofNumbered, eval, Formula.realize, hp]
  | all i p hp | ex i p hp =>
    have h (x : D) : (fun j =>
        (assign (fun j => (t j).subst (.var ∘ Fin.succ)) i (.var 0) j).eval (extend x v)) =
        assign (fun j => (t j).eval v) i x := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [OpenTerm.eval]
      · rw [assign_other _ _ _ _ hj, assign_other _ _ _ _ hj, OpenTerm.eval_subst]
        rfl
    simp only [ofNumbered, eval, Formula.realize, hp, h]

end OpenFormula

namespace Formula

def rename (r : Nat → Nat) : Formula → Formula
  | .falsum => .falsum
  | .equal i j => .equal (r i) (r j)
  | .part i j => .part (r i) (r j)
  | .labels i j => .labels (r i) (r j)
  | .conj p q => .conj (p.rename r) (q.rename r)
  | .disj p q => .disj (p.rename r) (q.rename r)
  | .imp p q => .imp (p.rename r) (q.rename r)
  | .iff p q => .iff (p.rename r) (q.rename r)
  | .neg p => .neg (p.rename r)
  | .all i p => .all (r i) (p.rename r)
  | .ex i p => .ex (r i) (p.rename r)

theorem realize_rename (p : Formula) (r : Nat → Nat)
    (hr : ∀ ⦃i j⦄, r i = r j → i = j)
    (M : LanguageStructure D) (v : Nat → D) :
    (p.rename r).realize M v ↔ p.realize M (v ∘ r) := by
  induction p generalizing v with
  | falsum | equal | part | labels => rfl
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | iff p q hp hq =>
    simp only [rename, realize, hp, hq]
  | neg p hp => simp only [rename, realize, hp]
  | all i p hp | ex i p hp =>
    have h (x : D) : assign v (r i) x ∘ r = assign (v ∘ r) i x := by
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · have hr' : r j ≠ r i := fun e => hj (hr e)
        simp [Function.comp_def, assign_other _ _ _ _ hj, assign_other _ _ _ _ hr']
    simp only [rename, realize, hp, h]

end Formula

/-- A formula with its intended semantics in a finite variable context. -/
structure Defined (M : LanguageStructure D) (n : Nat) (p : (Fin n → D) → Prop) where
  formula : OpenFormula D n
  correct : ∀ v, formula.eval M v ↔ p v

namespace OpenFormula

/-
The numbered compiler reserves even positions for free and bound variables.
The two children of a binary connective use disjoint odd positions for constants.
-/

private def leftIndex (i : Nat) : Nat := if i % 2 = 0 then i else 2 * i - 1
private def rightIndex (i : Nat) : Nat := if i % 2 = 0 then i else 2 * i + 1

private theorem left_inj : ∀ ⦃i j⦄, leftIndex i = leftIndex j → i = j := by
  intro i j h
  unfold leftIndex at h
  split at h <;> split at h <;> omega

private theorem right_inj : ∀ ⦃i j⦄, rightIndex i = rightIndex j → i = j := by
  intro i j h
  unfold rightIndex at h
  split at h <;> split at h <;> omega

private def varIndex (i : Fin n) : Nat := 2 * (n - 1 - i.val)

private structure Encoding (D : Type u) where
  formula : Formula
  parameters : Nat → D

private def termIndex (slot : Nat) : OpenTerm D n → Nat
  | .var i => varIndex i
  | .param _ => slot

private def termValue (default : D) : OpenTerm D n → D
  | .param a => a
  | .var _ => default

private def atom (f : Nat → Nat → Formula) (d : D) (a b : OpenTerm D n) : Encoding D :=
  ⟨f (termIndex 1 a) (termIndex 3 b), fun i =>
    if i = 1 then termValue d a else termValue d b⟩

private def join (f : Formula → Formula → Formula) (p q : Encoding D) : Encoding D :=
  ⟨f (p.formula.rename leftIndex) (q.formula.rename rightIndex), fun i =>
    if i % 4 = 1 then p.parameters ((i + 1) / 2) else q.parameters (i / 2)⟩

private def encode (d : D) : OpenFormula D n → Encoding D
  | .falsum => ⟨.falsum, fun _ => d⟩
  | .equal a b => atom .equal d a b
  | .part a b => atom .part d a b
  | .labels a b => atom .labels d a b
  | .conj p q => join .conj (encode d p) (encode d q)
  | .disj p q => join .disj (encode d p) (encode d q)
  | .imp p q => join .imp (encode d p) (encode d q)
  | .iff p q => join .iff (encode d p) (encode d q)
  | .neg p => ⟨.neg (encode d p).formula, (encode d p).parameters⟩
  | .all p => ⟨.all (2 * n) (encode d p).formula, (encode d p).parameters⟩
  | .ex p => ⟨.ex (2 * n) (encode d p).formula, (encode d p).parameters⟩

private theorem termIndex_left (a b : OpenTerm D n) (v : Fin n → D)
    (w : Nat → D) (d : D) (f : Nat → Nat → Formula)
    (h : ∀ i, w (varIndex i) = v i)
    (hp : ∀ i, i % 2 = 1 → w i = (atom f d a b).parameters i) :
    w (termIndex 1 a) = a.eval v := by
  cases a with
  | var i => exact h i
  | param a => simpa [termIndex, OpenTerm.eval, atom, termValue] using hp 1 (by decide)

private theorem termIndex_right (a b : OpenTerm D n) (v : Fin n → D)
    (w : Nat → D) (d : D) (f : Nat → Nat → Formula)
    (h : ∀ i, w (varIndex i) = v i)
    (hp : ∀ i, i % 2 = 1 → w i = (atom f d a b).parameters i) :
    w (termIndex 3 b) = b.eval v := by
  cases b with
  | var i => exact h i
  | param b => simpa [termIndex, OpenTerm.eval, atom, termValue] using hp 3 (by decide)

private theorem join_left {f : Formula → Formula → Formula} {p q : Encoding D}
    {w : Nat → D} (h : ∀ i, i % 2 = 1 → w i = (join f p q).parameters i)
    (i : Nat) (hi : i % 2 = 1) : (w ∘ leftIndex) i = p.parameters i := by
  have he : leftIndex i % 2 = 1 := by unfold leftIndex; split <;> omega
  have h4 : leftIndex i % 4 = 1 := by unfold leftIndex; split <;> omega
  have h2 : (leftIndex i + 1) / 2 = i := by unfold leftIndex; split <;> omega
  simpa [Function.comp_def, join, h4, h2] using h (leftIndex i) he

private theorem join_right {f : Formula → Formula → Formula} {p q : Encoding D}
    {w : Nat → D} (h : ∀ i, i % 2 = 1 → w i = (join f p q).parameters i)
    (i : Nat) (hi : i % 2 = 1) : (w ∘ rightIndex) i = q.parameters i := by
  have he : rightIndex i % 2 = 1 := by unfold rightIndex; split <;> omega
  have h4 : rightIndex i % 4 ≠ 1 := by unfold rightIndex; split <;> omega
  have h2 : rightIndex i / 2 = i := by unfold rightIndex; split <;> omega
  simpa [Function.comp_def, join, h4, h2] using h (rightIndex i) he

private theorem varIndex_zero : varIndex (0 : Fin (n + 1)) = 2 * n := by
  simp [varIndex]

private theorem varIndex_succ (i : Fin n) : varIndex i.succ = varIndex i := by
  simp only [varIndex, Fin.val_succ]
  omega

private theorem assigned_variables (v : Fin n → D) (w : Nat → D)
    (h : ∀ i, w (varIndex i) = v i) (x : D) (i : Fin (n + 1)) :
    assign w (2 * n) x (varIndex i) = extend x v i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [varIndex_zero]
  · have hn : varIndex j ≠ 2 * n := by
      have hj := j.isLt
      unfold varIndex
      omega
    simpa [varIndex_succ, hn] using h j

private theorem encode_correct (p : OpenFormula D n) (M : LanguageStructure D) (d : D)
    (v : Fin n → D) (w : Nat → D) (h : ∀ i, w (varIndex i) = v i)
    (hp : ∀ i, i % 2 = 1 → w i = (encode d p).parameters i) :
    (encode d p).formula.realize M w ↔ p.eval M v := by
  induction p generalizing w with
  | falsum => rfl
  | equal a b | part a b | labels a b =>
    simp only [encode] at hp
    simp only [encode, atom, Formula.realize, eval]
    rw [termIndex_left a b v w d _ h hp, termIndex_right a b v w d _ h hp]
  | conj p q ihp ihq | disj p q ihp ihq | imp p q ihp ihq | iff p q ihp ihq =>
    have hl : ∀ i, (w ∘ leftIndex) (varIndex i) = v i := by
      intro i
      simpa [Function.comp_def, leftIndex, varIndex] using h i
    have hr : ∀ i, (w ∘ rightIndex) (varIndex i) = v i := by
      intro i
      simpa [Function.comp_def, rightIndex, varIndex] using h i
    have he := ihp v (w ∘ leftIndex) hl (join_left hp)
    have he' := ihq v (w ∘ rightIndex) hr (join_right hp)
    simp only [encode, join, Formula.realize, eval, Formula.realize_rename _ _ left_inj,
      Formula.realize_rename _ _ right_inj, he, he']
  | neg p ih =>
    simp only [encode, Formula.realize, eval, ih v w h hp]
  | @all k p ih | @ex k p ih =>
    have hq (x : D) : (encode d p).formula.realize M (assign w (2 * k) x) ↔
        p.eval M (extend x v) := by
      apply ih _ _ (assigned_variables v w h x)
      intro i hi
      have hne : i ≠ 2 * k := by omega
      exact (assign_other w _ i x hne).trans (hp i hi)
    simp only [encode, Formula.realize, eval, hq]

/-- Numbered presentation of an open formula. The even coordinates
(2(n-1-i)) are its arguments and the odd coordinates hold its parameters. -/
theorem numbered {D : Type u} (p : OpenFormula D n) (M : LanguageStructure D) (d : D) :
    ∃ f : Formula, ∃ params : Nat → D, ∀ (v : Fin n → D) (w : Nat → D),
      (∀ i : Fin n, w (2 * (n - 1 - i.val)) = v i) →
      (∀ i, i % 2 = 1 → w i = params i) → (f.realize M w ↔ p.eval M v) := by
  exact ⟨(encode d p).formula,(encode d p).parameters,fun v w hv hp =>
    encode_correct p M d v w hv hp⟩

/-- A one-variable open formula induces an instance of the original
numbered comprehension scheme. -/
theorem definable₁ (p : OpenFormula D 1) (M : LanguageStructure D) (d : D) :
    Definable₁ M (fun x => p.eval M (fun _ => x)) := by
  refine ⟨(encode d p).formula, (encode d p).parameters, fun x => ?_⟩
  symm
  apply encode_correct
  · intro i
    simp [varIndex]
  · intro i hi
    exact assign_other _ _ _ _ (by omega)

private def swapOne (i : Nat) : Nat := if i = 1 then 2 else if i = 2 then 1 else i

private theorem swapOne_inj : ∀ ⦃i j⦄, swapOne i = swapOne j → i = j := by
  intro i j h
  by_cases i = 1 <;> by_cases i = 2 <;> by_cases j = 1 <;> by_cases j = 2 <;>
    simp [swapOne, *] at h <;> omega

/-- Two free coordinates are transferred to the indices 0 and 1 of
the original Size schema. -/
theorem definable₂ (p : OpenFormula D 2) (M : LanguageStructure D) (d : D) :
    Definable₂ M (fun x y => p.eval M (extend y (fun _ => x))) := by
  refine ⟨(encode d p).formula.rename swapOne,
    fun i => (encode d p).parameters (swapOne i), fun x y => ?_⟩
  rw [Formula.realize_rename _ _ swapOne_inj]
  symm
  apply encode_correct
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [varIndex_zero, swapOne]
    · simp [varIndex, swapOne, assign]
  · intro i hi
    have h0 : swapOne i ≠ 0 := by by_cases i = 1 <;> by_cases i = 2 <;> simp [swapOne, *] <;> omega
    have h1 : swapOne i ≠ 1 := by by_cases i = 1 <;> by_cases i = 2 <;> simp [swapOne, *] <;> omega
    have h : swapOne (swapOne i) = i := by
      by_cases i = 1 <;> by_cases i = 2 <;> simp [swapOne, *]
    simp [assign_other _ _ _ _ h0, assign_other _ _ _ _ h1, h]

end OpenFormula

namespace Defined

noncomputable def ofDefinable₁ {M : LanguageStructure D} {p : D → Prop}
    (h : Definable₁ M p) : Defined M 1 (fun v => p (v 0)) := by
  let f := Classical.choose h
  let v := Classical.choose (Classical.choose_spec h)
  let t : Nat → OpenTerm D 1 := fun i => if i = 0 then .var 0 else .param (v i)
  refine ⟨OpenFormula.ofNumbered t f, fun w => ?_⟩
  rw [OpenFormula.eval_ofNumbered]
  have he : (fun i => (t i).eval w) = assign v 0 (w 0) := by
    funext i
    by_cases e : i = 0 <;> simp [e, t, assign, OpenTerm.eval]
  rw [he]
  exact (Classical.choose_spec (Classical.choose_spec h) (w 0)).symm

noncomputable def ofDefinable₂ {M : LanguageStructure D} {p : D → D → Prop}
    (h : Definable₂ M p) : Defined M 2 (fun v => p (v 0) (v 1)) := by
  let f := Classical.choose h
  let v := Classical.choose (Classical.choose_spec h)
  let t : Nat → OpenTerm D 2 := fun i =>
    if i = 1 then .var 1 else if i = 0 then .var 0 else .param (v i)
  refine ⟨OpenFormula.ofNumbered t f, fun w => ?_⟩
  rw [OpenFormula.eval_ofNumbered]
  have he : (fun i => (t i).eval w) = assign (assign v 0 (w 0)) 1 (w 1) := by
    funext i
    by_cases e : i = 1 <;> by_cases e' : i = 0 <;>
      simp [e, e', t, assign, OpenTerm.eval]
  rw [he]
  exact (Classical.choose_spec (Classical.choose_spec h) (w 0) (w 1)).symm

end Defined

end Mereology
