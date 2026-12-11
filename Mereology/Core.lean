import Mereology.Language

namespace Mereology

universe u
variable {D : Type u}

namespace LanguageStructure

variable (M : LanguageStructure D)

def Atom (a : D) : Prop := ∀ x, M.part x a → x = a
def AtomicPart (a x : D) : Prop := M.Atom a ∧ M.part a x
def Empty (e : D) : Prop := M.Atom e ∧ ¬ ∃ x, M.labels e x
def Labeled (x : D) : Prop := ∃ a, M.labels a x
def Member (x y : D) : Prop := ∃ a, M.labels a x ∧ M.part a y
def HasType (x e : D) : Prop := M.Labeled x ∧ M.Empty e ∧ M.part e x
def EmptyAggregate (z : D) : Prop := ∀ a, M.AtomicPart a z → M.Empty a

def Step (a b : D) : Prop :=
  ∃ x y, M.HasType x a ∧ M.HasType y b ∧ M.Member x y

def Down (z : D) : Prop :=
  M.EmptyAggregate z ∧ ∀ a b, M.AtomicPart a z → M.Step b a → M.AtomicPart b z

def Reach (a b : D) : Prop :=
  M.Empty a ∧ M.Empty b ∧ ∀ z, M.Down z → M.AtomicPart b z → M.AtomicPart a z

def Below (a b : D) : Prop := M.Reach a b ∧ a ≠ b

def Limit (e : D) : Prop :=
  M.Empty e ∧ (∃ d, M.Below d e) ∧ ∀ d, M.Below d e → ∃ b, M.Below d b ∧ M.Below b e

def Extension (p : D → Prop) (z : D) : Prop :=
  ∀ x, M.Member x z ↔ p x

def Fusion (p : D → Prop) (z : D) : Prop :=
  ∀ a, M.AtomicPart a z ↔ M.Atom a ∧ p a

end LanguageStructure

open LanguageStructure

/-- The schemes quantify over first-order formula denotations with parameters. -/
structure Core (M : LanguageStructure D) : Prop where
  partRefl : ∀ x, M.part x x
  partAntisymm : ∀ {x y}, M.part x y → M.part y x → x = y
  partTrans : ∀ {x y z}, M.part x y → M.part y z → M.part x z
  supplementation : ∀ {x y}, ¬ M.part x y →
    ∃ z, M.part z x ∧ ¬ ∃ w, M.part w z ∧ M.part w y
  atomicity : ∀ x, ∃ a, M.AtomicPart a x
  noBottom : ¬ ∃ b, ∀ x, M.part b x
  atomicComprehension : ∀ p, Definable₁ M p →
    (∃ a, M.Atom a ∧ p a) → ∃ z, M.Fusion p z
  labelBijective : ∀ {a b x y}, M.labels a x → M.labels b y → (a = b ↔ x = y)
  labelAtomic : ∀ {a x}, M.labels a x → M.Atom a
  uniqueEmpty : ∀ {a x}, M.labels a x → ∃! e, M.Empty e ∧ M.part e x
  irreflexiveDescent : ∀ a, ¬ M.Step a a
  leastEmptyPart : ∀ z, M.EmptyAggregate z →
    ∃! r, M.AtomicPart r z ∧ ∀ a, M.AtomicPart a z → a ≠ r → M.Below r a
  successorComprehension : ∀ p, Definable₁ M p →
    (∃ e, M.Empty e ∧ ∀ x, p x → M.HasType x e) →
    ∃ z, M.Labeled z ∧ M.Extension p z
  limitComprehension : ∀ p e, Definable₁ M p → M.Empty e →
    (∃ x, p x) →
    (∀ x, p x → ∃ a, M.HasType x a ∧ M.Below a e) →
    (∀ a, M.Below a e → ∃ x b, p x ∧ M.HasType x b ∧ M.Below a b) →
    ∃ z, M.HasType z e ∧ M.Extension p z
  infinity : ∃ e, M.Limit e
  restriction : ∀ e, M.Empty e → ∃ x, M.HasType x e
  cofinalBoundedness : ∀ p, Definable₂ M p → ∀ s, M.Labeled s →
    (∀ x, M.Member x s → ∃! e, M.Empty e ∧ p x e) →
    ∃ b, M.Empty b ∧ ∀ x e, M.Member x s → M.Empty e → p x e → M.Below e b

/-- A conservative choice of external syntax sorts for the checked expansion:
formulas are Lean inductive syntax and assignments are actual object valuations. -/
structure ExternalSatisfaction (M : LanguageStructure D) where
  sat : Formula → (Nat → D) → Prop
  correct : ∀ f v, sat f v ↔ f.realize M v

def ExternalSatisfaction.standard (M : LanguageStructure D) : ExternalSatisfaction M :=
  ⟨fun f v => f.realize M v, fun _ _ => Iff.rfl⟩

end Mereology
