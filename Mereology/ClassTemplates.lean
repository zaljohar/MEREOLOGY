import Mereology.AmbientOrdinals

namespace Mereology

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

abbrev VariableMap (Δ Γ : List Kind) := ∀ s, Variable s Δ → Variable s Γ

namespace VariableMap

def lift (r : VariableMap Δ Γ) (s : Kind) : VariableMap (s :: Δ) (s :: Γ) :=
  fun _ v => match v with
  | .zero => .zero
  | .succ i => .succ (r _ i)

end VariableMap

namespace TwoSortedModel.Valuation

def pull (v : N.Valuation Γ) (r : VariableMap Δ Γ) : N.Valuation Δ :=
  fun s i => v s (r s i)

def append : {Δ Γ : List Kind} → N.Valuation Δ → N.Valuation Γ → N.Valuation (Δ ++ Γ)
  | [], _, _, w => w
  | _ :: _, _, v, w => fun _ i => match i with
    | .zero => v _ .zero
    | .succ j => append (fun _ k => v _ (.succ k)) w _ j

@[simp] theorem push_append (v : N.Valuation Γ) (w : N.Valuation Δ) (x : N.domain s) :
    (v.push x).append w = (v.append w).push x := by
  funext t i
  cases i <;> rfl

@[simp] theorem nil_append (v : N.Valuation Δ) : N.noParams.append v = v := rfl

@[simp] theorem push_pull (v : N.Valuation Γ) (r : VariableMap Δ Γ) (x : N.domain s) :
    (v.push x).pull (r.lift s) = (v.pull r).push x := by
  funext t j
  cases j <;> rfl

end TwoSortedModel.Valuation

namespace ClassFormula

def rename (r : VariableMap Δ Γ) : ClassFormula Δ → ClassFormula Γ
  | .falsum => .falsum
  | .setEq i j => .setEq (r _ i) (r _ j)
  | .classEq i j => .classEq (r _ i) (r _ j)
  | .setMem i j => .setMem (r _ i) (r _ j)
  | .classMem i j => .classMem (r _ i) (r _ j)
  | .conj p q => .conj (p.rename r) (q.rename r)
  | .disj p q => .disj (p.rename r) (q.rename r)
  | .imp p q => .imp (p.rename r) (q.rename r)
  | .iff p q => .iff (p.rename r) (q.rename r)
  | .neg p => .neg (p.rename r)
  | .all s p => .all s (p.rename (r.lift s))
  | .ex s p => .ex s (p.rename (r.lift s))

@[simp] theorem holds_rename (f : ClassFormula Δ) (r : VariableMap Δ Γ)
    (v : N.Valuation Γ) : (f.rename r).holds N v ↔ f.holds N (v.pull r) := by
  induction f generalizing Γ with
  | falsum | setEq | classEq | setMem | classMem => rfl
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | iff p q hp hq =>
    simp only [rename,holds,hp,hq]
  | neg p hp => simp only [rename,holds,hp]
  | all s p hp | ex s p hp =>
    simp only [rename,holds,hp,TwoSortedModel.Valuation.push_pull]

end ClassFormula

namespace VariableMap

def merge (r : VariableMap Δ Ω) (t : VariableMap Γ Ω) : VariableMap (Δ ++ Γ) Ω :=
  match Δ with
  | [] => t
  | _ :: _ => fun _ v => match v with
    | .zero => r _ .zero
    | .succ i => merge (fun _ j => r _ (.succ j)) t _ i

def left (Γ : List Kind) : VariableMap Δ (Δ ++ Γ) :=
  match Δ with
  | [] => fun _ i => nomatch i
  | _ :: _ => fun _ i => match i with
    | .zero => .zero
    | .succ j => .succ (left Γ _ j)

def right (Δ : List Kind) : VariableMap Γ (Δ ++ Γ) :=
  match Δ with
  | [] => fun _ i => i
  | _ :: Δ => fun _ i => .succ (right Δ _ i)

end VariableMap

namespace TwoSortedModel.Valuation

@[simp] theorem append_merge (v : N.Valuation Δ) (w : N.Valuation Γ)
    (v' : N.Valuation Ω) (r : VariableMap Δ Ω) (t : VariableMap Γ Ω)
    (hv : v'.pull r = v) (hw : v'.pull t = w) :
    v'.pull (r.merge t) = v.append w := by
  induction Δ with
  | nil => exact hw
  | cons s Δ ih =>
    funext a i
    cases i with
    | zero => exact congrFun (congrFun hv s) .zero
    | succ j =>
      apply congrFun (congrFun (ih (fun _ k => v _ (.succ k))
        (fun _ k => r _ (.succ k)) (by rw [← hv]; rfl)) a) j

@[simp] theorem append_left (v : N.Valuation Δ) (w : N.Valuation Γ) :
    (v.append w).pull (VariableMap.left Γ) = v := by
  induction Δ with
  | nil => funext s i; cases i
  | cons s Δ ih =>
    funext t i
    cases i with
    | zero => rfl
    | succ j => exact congrFun (congrFun (ih (fun _ k => v _ (.succ k))) t) j

@[simp] theorem append_right (v : N.Valuation Δ) (w : N.Valuation Γ) :
    (v.append w).pull (VariableMap.right Δ) = w := by
  induction Δ with
  | nil => rfl
  | cons s Δ ih => exact ih (fun _ k => v _ (.succ k))

end TwoSortedModel.Valuation

/-- An ambient formula with an explicit context for the open variables
and private parameters with their assigned values. -/
structure ClassTemplate (N : TwoSortedModel U Cl) (Γ : List Kind) where
  params : List Kind
  formula : ClassFormula (Γ ++ params)
  values : N.Valuation params

namespace ClassTemplate

def holds (p : ClassTemplate N Γ) (v : N.Valuation Γ) : Prop :=
  p.formula.holds N (v.append p.values)

def atom (p : ClassFormula Γ) : ClassTemplate N Γ where
  params := []
  formula := p.rename (VariableMap.left [])
  values := N.noParams

@[simp] theorem holds_atom (p : ClassFormula Γ) (v : N.Valuation Γ) :
    (atom (N := N) p).holds v ↔ p.holds N v := by
  simp [atom,holds]

def rename (r : VariableMap Δ Γ) (p : ClassTemplate N Δ) : ClassTemplate N Γ :=
  ⟨p.params,p.formula.rename
    (VariableMap.merge (fun s i => VariableMap.left p.params s (r s i)) (VariableMap.right Γ)),p.values⟩

@[simp] theorem holds_rename (r : VariableMap Δ Γ) (p : ClassTemplate N Δ)
    (v : N.Valuation Γ) : (rename r p).holds v ↔ p.holds (v.pull r) := by
  simp only [rename,holds,ClassFormula.holds_rename]
  apply Iff.of_eq
  congr 1
  apply TwoSortedModel.Valuation.append_merge
  · change ((v.append p.values).pull (VariableMap.left p.params)).pull r = v.pull r
    rw [TwoSortedModel.Valuation.append_left]
  · exact TwoSortedModel.Valuation.append_right ..

private def leftParams (p : ClassTemplate N Γ) (Δ : List Kind) :
    ClassFormula (Γ ++ (p.params ++ Δ)) :=
  p.formula.rename ((VariableMap.left _).merge
    (fun s i => VariableMap.right Γ s (VariableMap.left Δ s i)))

private def rightParams (p : ClassTemplate N Γ) (Δ : List Kind) :
    ClassFormula (Γ ++ (Δ ++ p.params)) :=
  p.formula.rename ((VariableMap.left _).merge
    (fun s i => VariableMap.right Γ s (VariableMap.right Δ s i)))

@[simp] private theorem holds_leftParams (p : ClassTemplate N Γ) (w : N.Valuation Δ)
    (v : N.Valuation Γ) : (p.leftParams Δ).holds N (v.append (p.values.append w)) ↔ p.holds v := by
  simp only [leftParams,ClassFormula.holds_rename,holds]
  apply Iff.of_eq
  congr 1
  apply TwoSortedModel.Valuation.append_merge
  · exact TwoSortedModel.Valuation.append_left ..
  · change ((v.append (p.values.append w)).pull (VariableMap.right Γ)).pull
      (VariableMap.left Δ) = p.values
    simp

@[simp] private theorem holds_rightParams (p : ClassTemplate N Γ) (w : N.Valuation Δ)
    (v : N.Valuation Γ) : (p.rightParams Δ).holds N (v.append (w.append p.values)) ↔ p.holds v := by
  simp only [rightParams,ClassFormula.holds_rename,holds]
  apply Iff.of_eq
  congr 1
  apply TwoSortedModel.Valuation.append_merge
  · exact TwoSortedModel.Valuation.append_left ..
  · change ((v.append (w.append p.values)).pull (VariableMap.right Γ)).pull
      (VariableMap.right Δ) = p.values
    simp

private def binary (f : ∀ {δ}, ClassFormula δ → ClassFormula δ → ClassFormula δ)
    (p q : ClassTemplate N Γ) : ClassTemplate N Γ :=
  ⟨p.params ++ q.params,f (p.leftParams q.params) (q.rightParams p.params),
    p.values.append q.values⟩

def conj (p q : ClassTemplate N Γ) := binary (fun a b => .conj a b) p q
def disj (p q : ClassTemplate N Γ) := binary (fun a b => .disj a b) p q
def imp (p q : ClassTemplate N Γ) := binary (fun a b => .imp a b) p q
def iff (p q : ClassTemplate N Γ) := binary (fun a b => .iff a b) p q
def neg (p : ClassTemplate N Γ) : ClassTemplate N Γ := ⟨p.params,.neg p.formula,p.values⟩
def all (s : Kind) (p : ClassTemplate N (s :: Γ)) : ClassTemplate N Γ :=
  ⟨p.params,.all s p.formula,p.values⟩
def ex (s : Kind) (p : ClassTemplate N (s :: Γ)) : ClassTemplate N Γ :=
  ⟨p.params,.ex s p.formula,p.values⟩

@[simp] theorem holds_conj (p q : ClassTemplate N Γ) (v : N.Valuation Γ) :
    (p.conj q).holds v ↔ p.holds v ∧ q.holds v := by simp [conj,binary,holds,ClassFormula.holds,holds_leftParams,holds_rightParams]
@[simp] theorem holds_disj (p q : ClassTemplate N Γ) (v : N.Valuation Γ) :
    (p.disj q).holds v ↔ p.holds v ∨ q.holds v := by simp [disj,binary,holds,ClassFormula.holds,holds_leftParams,holds_rightParams]
@[simp] theorem holds_imp (p q : ClassTemplate N Γ) (v : N.Valuation Γ) :
    (p.imp q).holds v ↔ (p.holds v → q.holds v) := by simp [imp,binary,holds,ClassFormula.holds,holds_leftParams,holds_rightParams]
@[simp] theorem holds_iff (p q : ClassTemplate N Γ) (v : N.Valuation Γ) :
    (p.iff q).holds v ↔ (p.holds v ↔ q.holds v) := by simp [iff,binary,holds,ClassFormula.holds,holds_leftParams,holds_rightParams]
@[simp] theorem holds_neg (p : ClassTemplate N Γ) (v : N.Valuation Γ) :
    p.neg.holds v ↔ ¬ p.holds v := Iff.rfl
@[simp] theorem holds_all (s : Kind) (p : ClassTemplate N (s :: Γ)) (v : N.Valuation Γ) :
    (p.all s).holds v ↔ ∀ x : N.domain s, p.holds (v.push x) := by
  simp only [all,holds,ClassFormula.holds,TwoSortedModel.Valuation.push_append]
@[simp] theorem holds_ex (s : Kind) (p : ClassTemplate N (s :: Γ)) (v : N.Valuation Γ) :
    (p.ex s).holds v ↔ ∃ x : N.domain s, p.holds (v.push x) := by
  simp only [ex,holds,ClassFormula.holds,TwoSortedModel.Valuation.push_append]

private def supply (r : VariableMap Γ Δ) (i : Variable s Δ) : VariableMap (s :: Γ) Δ :=
  fun _ j => match j with
  | .zero => i
  | .succ k => r _ k

def at1 (p : ClassTemplate N [s]) (a : Variable s Γ) : ClassTemplate N Γ :=
  p.rename (supply (show VariableMap [] Γ from fun _ i => nomatch i) a)

def at2 (p : ClassTemplate N [s,t]) (a : Variable s Γ) (b : Variable t Γ) :
    ClassTemplate N Γ :=
  p.rename (supply (supply (show VariableMap [] Γ from fun _ i => nomatch i) b) a)

def at3 (p : ClassTemplate N [s,t,k]) (a : Variable s Γ) (b : Variable t Γ)
    (c : Variable k Γ) : ClassTemplate N Γ :=
  p.rename (supply (supply (supply (show VariableMap [] Γ from fun _ i => nomatch i) c) b) a)

def at4 (p : ClassTemplate N [s,t,k,l]) (a : Variable s Γ) (b : Variable t Γ)
    (c : Variable k Γ) (d : Variable l Γ) : ClassTemplate N Γ :=
  p.rename (supply (supply (supply (supply (show VariableMap [] Γ from fun _ i => nomatch i) d) c) b) a)

@[simp] theorem holds_at1 (p : ClassTemplate N [s]) (a : Variable s Γ) (v : N.Valuation Γ) :
    (p.at1 a).holds v ↔ p.holds (N.noParams.push (v s a)) := by
  rw [at1,holds_rename]
  apply Iff.of_eq
  congr 1
  funext r j
  cases j with
  | zero => rfl
  | succ j => cases j

@[simp] theorem holds_at2 (p : ClassTemplate N [s,t]) (a : Variable s Γ) (b : Variable t Γ)
    (v : N.Valuation Γ) :
    (p.at2 a b).holds v ↔ p.holds ((N.noParams.push (v t b)).push (v s a)) := by
  rw [at2,holds_rename]
  apply Iff.of_eq
  congr 1
  funext r j
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j => cases j

@[simp] theorem holds_at3 (p : ClassTemplate N [s,t,k]) (a : Variable s Γ) (b : Variable t Γ)
    (c : Variable k Γ) (v : N.Valuation Γ) :
    (p.at3 a b c).holds v ↔
      p.holds (((N.noParams.push (v k c)).push (v t b)).push (v s a)) := by
  rw [at3,holds_rename]
  apply Iff.of_eq
  congr 1
  funext r j
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j => cases j

@[simp] theorem holds_at4 (p : ClassTemplate N [s,t,k,l]) (a : Variable s Γ) (b : Variable t Γ)
    (c : Variable k Γ) (d : Variable l Γ) (v : N.Valuation Γ) :
    (p.at4 a b c d).holds v ↔
      p.holds ((((N.noParams.push (v l d)).push (v k c)).push (v t b)).push (v s a)) := by
  rw [at4,holds_rename]
  apply Iff.of_eq
  congr 1
  funext r j
  cases j with
  | zero => rfl
  | succ j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j => cases j

def use {s : Kind} (p : ClassTemplate N (s :: Γ)) (i : Variable s Γ) : ClassTemplate N Γ :=
  rename (supply (fun _ k => k) i) p

@[simp] theorem holds_use (p : ClassTemplate N (s :: Γ)) (i : Variable s Γ)
    (v : N.Valuation Γ) : (p.use i).holds v ↔ p.holds (v.push (v s i)) := by
  rw [use,holds_rename]
  apply Iff.of_eq
  congr 1
  funext t j
  cases j <;> rfl

private def fixMap (Γ Δ : List Kind) (s : Kind) : VariableMap (s :: (Γ ++ Δ)) (Γ ++ (s :: Δ)) :=
  supply (VariableMap.merge (VariableMap.left (s :: Δ))
    (fun t i => VariableMap.right Γ t (.succ i))) (VariableMap.right Γ _ .zero)

/-- Fix an open variable to a parameter of the same sort. -/
def fix (p : ClassTemplate N (s :: Γ)) (x : N.domain s) : ClassTemplate N Γ :=
  ⟨s :: p.params,p.formula.rename (fixMap Γ p.params s),p.values.push x⟩

@[simp] theorem holds_fix (p : ClassTemplate N (s :: Γ)) (x : N.domain s)
    (v : N.Valuation Γ) : (p.fix x).holds v ↔ p.holds (v.push x) := by
  simp only [fix,holds,ClassFormula.holds_rename,TwoSortedModel.Valuation.push_append]
  apply Iff.of_eq
  congr 1
  funext t i
  cases i with
  | zero =>
    exact congrFun (congrFun (TwoSortedModel.Valuation.append_right v (p.values.push x)) s) .zero
  | succ j =>
    apply congrFun (congrFun (TwoSortedModel.Valuation.append_merge v p.values
      (v.append (p.values.push x)) (VariableMap.left _) (fun t k => VariableMap.right Γ t (.succ k))
      (TwoSortedModel.Valuation.append_left ..) ?_) t) j
    change ((v.append (p.values.push x)).pull (VariableMap.right Γ)).pull
      (fun _ k => .succ k) = p.values
    rw [TwoSortedModel.Valuation.append_right]
    rfl

/-- Use an open variable or a fixed parameter as a template argument. -/
def argument (p : ClassTemplate N (s :: Γ)) : Variable s Γ ⊕ N.domain s → ClassTemplate N Γ
  | .inl i => p.use i
  | .inr x => p.fix x

@[simp] theorem holds_argument (p : ClassTemplate N (s :: Γ))
    (a : Variable s Γ ⊕ N.domain s) (v : N.Valuation Γ) :
    (p.argument a).holds v ↔ p.holds (v.push (a.elim (v s) id)) := by
  cases a <;> simp [argument]

theorem unary (p : ClassTemplate N [.set]) :
    N.DefinableUnary (fun x => p.holds (N.noParams.push (s := .set) x)) :=
  ⟨p.params,p.formula,p.values,fun _ => by simp [holds]⟩

theorem binarySet (p : ClassTemplate N [.set,.set]) :
    N.DefinableBinary (fun x y =>
      p.holds ((N.noParams.push (s := .set) y).push (s := .set) x)) :=
  ⟨p.params,p.formula,p.values,fun _ _ => by simp [holds]⟩

theorem comprehension (T : TwoSortedSetAxioms N) (p : ClassTemplate N [.set]) :
    ∃ c, ∀ x, N.inClass x c ↔ p.holds (N.noParams.push (s := .set) x) :=
  by simpa [holds] using T.comprehension p.formula p.values

end ClassTemplate
end Mereology
