import Lean

namespace Mereology

universe u

def ExistsUnique {D : Sort u} (p : D → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

syntax "∃! " ident ", " term : term
macro_rules
  | `(∃! $x:ident, $p) => `(ExistsUnique (fun $x => $p))

structure LanguageStructure (D : Type u) where
  part : D → D → Prop
  labels : D → D → Prop

/-- First-order formulas with numbered variables and two binary relation symbols. -/
inductive Formula where
  | falsum
  | equal (i j : Nat)
  | part (i j : Nat)
  | labels (i j : Nat)
  | conj (p q : Formula)
  | disj (p q : Formula)
  | imp (p q : Formula)
  | iff (p q : Formula)
  | neg (p : Formula)
  | all (i : Nat) (p : Formula)
  | ex (i : Nat) (p : Formula)
  deriving Repr

def assign {D : Type u} (v : Nat → D) (i : Nat) (x : D) : Nat → D :=
  fun j => if j = i then x else v j

@[simp] theorem assign_same {D : Type u} (v : Nat → D) (i : Nat) (x : D) :
    assign v i x i = x := by simp [assign]

@[simp] theorem assign_other {D : Type u} (v : Nat → D) (i j : Nat) (x : D)
    (h : j ≠ i) : assign v i x j = v j := by simp [assign, h]

def Formula.realize {D : Type u} (M : LanguageStructure D) (v : Nat → D) : Formula → Prop
  | .falsum => False
  | .equal i j => v i = v j
  | .part i j => M.part (v i) (v j)
  | .labels i j => M.labels (v i) (v j)
  | .conj p q => p.realize M v ∧ q.realize M v
  | .disj p q => p.realize M v ∨ q.realize M v
  | .imp p q => p.realize M v → q.realize M v
  | .iff p q => p.realize M v ↔ q.realize M v
  | .neg p => ¬ p.realize M v
  | .all i p => ∀ x, p.realize M (assign v i x)
  | .ex i p => ∃ x, p.realize M (assign v i x)

/-- A code and a valuation for its parameters. Coordinates 0 and 1 are
overridden by the distinguished input variables when needed. -/
def Definable₁ {D : Type u} (M : LanguageStructure D) (p : D → Prop) : Prop :=
  ∃ f : Formula, ∃ v : Nat → D, ∀ x, p x ↔ f.realize M (assign v 0 x)

def Definable₂ {D : Type u} (M : LanguageStructure D) (p : D → D → Prop) : Prop :=
  ∃ f : Formula, ∃ v : Nat → D, ∀ x y, p x y ↔ f.realize M (assign (assign v 0 x) 1 y)

end Mereology
