import Mereology.ClassTemplates

namespace Mereology

universe u v
variable {U Cl : Type u} {D : Type v} {N : TwoSortedModel U Cl} {M : LanguageStructure D}

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0

namespace ClassTemplate

abbrev Argument (N : TwoSortedModel U Cl) (Γ : List Kind) (s : Kind) :=
  Variable s Γ ⊕ N.domain s

def Argument.shift (a : Argument N Γ s) (t : Kind) : Argument N (t :: Γ) s :=
  a.map .succ id

def Argument.read (a : Argument N Γ s) (v : N.Valuation Γ) : N.domain s :=
  a.elim (v s) id

@[simp] theorem Argument.read_shift (a : Argument N Γ s) (v : N.Valuation Γ)
    (x : N.domain t) : (a.shift t).read (v.push x) = a.read v := by
  cases a <;> rfl

def binaryArgs (p : ClassTemplate N [s,t]) (a : Argument N Γ s)
    (b : Argument N Γ t) : ClassTemplate N Γ :=
  ((p.at2 (Γ := s :: t :: Γ) v0 v1).argument (a.shift t)).argument b

@[simp] theorem holds_binaryArgs (p : ClassTemplate N [s,t]) (a : Argument N Γ s)
    (b : Argument N Γ t) (v : N.Valuation Γ) :
    (p.binaryArgs a b).holds v ↔
      p.holds ((N.noParams.push (b.read v)).push (a.read v)) := by
  simp only [binaryArgs,holds_argument,holds_at2,TwoSortedModel.Valuation.push]
  change p.holds ((N.noParams.push (b.read v)).push
      ((a.shift t).read (v.push (b.read v)))) ↔ _
  rw [Argument.read_shift]

end ClassTemplate

/-- A mereological domain interpreted as a definable part of the class
sort. The compiler relativizes both kinds of quantifier to this domain. -/
structure ClassInterpretation (N : TwoSortedModel U Cl) (M : LanguageStructure D) where
  repr : D → Cl
  injective : ∀ {a b}, repr a = repr b → a = b
  domain : ClassTemplate N [.class]
  domain_correct : ∀ c, domain.holds (N.noParams.push c) ↔ ∃ a, repr a = c
  part : ClassTemplate N [.class,.class]
  part_correct : ∀ a b, part.holds ((N.noParams.push (s := .class) (repr b)).push (repr a)) ↔ M.part a b
  labels : ClassTemplate N [.class,.class]
  labels_correct : ∀ a b, labels.holds ((N.noParams.push (s := .class) (repr b)).push (repr a)) ↔ M.labels a b

namespace ClassInterpretation

variable (E : ClassInterpretation N M)

private def rebind (v : Nat → ClassTemplate.Argument N Γ .class) (i : Nat) :
    Nat → ClassTemplate.Argument N (.class :: Γ) .class :=
  assign (fun j => (v j).shift .class) i (.inl v0)

def translate (v : Nat → ClassTemplate.Argument N Γ .class) : Formula → ClassTemplate N Γ
  | .falsum => .atom .falsum
  | .equal i j => (ClassTemplate.atom (.classEq v0 v1)).binaryArgs (v i) (v j)
  | .part i j => E.part.binaryArgs (v i) (v j)
  | .labels i j => E.labels.binaryArgs (v i) (v j)
  | .conj p q => (translate v p).conj (translate v q)
  | .disj p q => (translate v p).disj (translate v q)
  | .imp p q => (translate v p).imp (translate v q)
  | .iff p q => (translate v p).iff (translate v q)
  | .neg p => (translate v p).neg
  | .all i p => ((E.domain.at1 v0).imp (translate (rebind v i) p)).all .class
  | .ex i p => ((E.domain.at1 v0).conj (translate (rebind v i) p)).ex .class

private theorem rebind_correct (v : Nat → ClassTemplate.Argument N Γ .class)
    (w : N.Valuation Γ) (d : Nat → D) (hv : ∀ i, (v i).read w = E.repr (d i))
    (i : Nat) (a : D) (j : Nat) :
    (rebind v i j).read (w.push (E.repr a)) = E.repr (assign d i a j) := by
  by_cases h : j = i
  · subst j
    simp only [rebind,assign_same]
    rfl
  · rw [rebind,assign_other _ _ _ _ h,assign_other _ _ _ _ h,
      ClassTemplate.Argument.read_shift,hv]

theorem translate_correct (p : Formula) (v : Nat → ClassTemplate.Argument N Γ .class)
    (w : N.Valuation Γ) (d : Nat → D) (hv : ∀ i, (v i).read w = E.repr (d i)) :
    (E.translate v p).holds w ↔ p.realize M d := by
  induction p generalizing Γ d with
  | falsum => simp only [translate,ClassTemplate.holds_atom,ClassFormula.holds,Formula.realize]
  | equal i j =>
    simp only [translate,ClassTemplate.holds_binaryArgs,hv,ClassTemplate.holds_atom,
      ClassFormula.holds,TwoSortedModel.Valuation.push,Formula.realize]
    exact ⟨E.injective,congrArg E.repr⟩
  | part i j =>
    simpa only [translate,ClassTemplate.holds_binaryArgs,hv,Formula.realize] using
      E.part_correct (d i) (d j)
  | labels i j =>
    simpa only [translate,ClassTemplate.holds_binaryArgs,hv,Formula.realize] using
      E.labels_correct (d i) (d j)
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | iff p q hp hq =>
    simp only [translate,ClassTemplate.holds_conj,ClassTemplate.holds_disj,
      ClassTemplate.holds_imp,ClassTemplate.holds_iff,Formula.realize,hp _ _ _ hv,hq _ _ _ hv]
  | neg p hp =>
    simp only [translate,ClassTemplate.holds_neg,Formula.realize,hp _ _ _ hv]
  | all i p hp =>
    simp only [translate,ClassTemplate.holds_all,ClassTemplate.holds_imp,
      ClassTemplate.holds_at1,TwoSortedModel.Valuation.push,Formula.realize,E.domain_correct]
    constructor
    · intro h a
      exact (hp _ _ _ (E.rebind_correct v w d hv i a)).mp (h (E.repr a) ⟨a,rfl⟩)
    · rintro h _ ⟨a,rfl⟩
      exact (hp _ _ _ (E.rebind_correct v w d hv i a)).mpr (h a)
  | ex i p hp =>
    simp only [translate,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
      ClassTemplate.holds_at1,TwoSortedModel.Valuation.push,Formula.realize,E.domain_correct]
    constructor
    · rintro ⟨_,⟨a,rfl⟩,h⟩
      exact ⟨a,(hp _ _ _ (E.rebind_correct v w d hv i a)).mp h⟩
    · rintro ⟨a,h⟩
      exact ⟨E.repr a,⟨a,rfl⟩,(hp _ _ _ (E.rebind_correct v w d hv i a)).mpr h⟩

/-- Substitute one distinguished class variable in a numbered formula.
All other free variables retain their given parameter assignment. -/
def unaryFormula (p : Formula) (d : Nat → D) : ClassTemplate N [.class] := by
  classical
  exact E.translate (assign (fun i => .inr (E.repr (d i))) 0 (.inl v0)) p

theorem unary_correct (p : Formula) (d : Nat → D) (a : D) :
    (E.unaryFormula p d).holds (N.noParams.push (E.repr a)) ↔ p.realize M (assign d 0 a) := by
  unfold unaryFormula
  apply E.translate_correct
  intro i
  by_cases h : i = 0
  · subst i
    simp only [assign_same]
    rfl
  · simp only [assign_other _ _ _ _ h]
    rfl

def binaryFormula (p : Formula) (d : Nat → D) : ClassTemplate N [.class,.class] := by
  classical
  exact E.translate (assign (assign (fun i => .inr (E.repr (d i))) 0 (.inl v0)) 1 (.inl v1)) p

theorem binary_correct (p : Formula) (d : Nat → D) (a b : D) :
    (E.binaryFormula p d).holds ((N.noParams.push (s := .class) (E.repr b)).push (E.repr a)) ↔
      p.realize M (assign (assign d 0 a) 1 b) := by
  unfold binaryFormula
  apply E.translate_correct
  intro i
  by_cases h : i = 1
  · subst i
    simp only [assign_same]
    rfl
  · simp only [assign_other _ _ _ _ h]
    by_cases h' : i = 0
    · subst i
      simp only [assign_same]
      rfl
    · simp only [assign_other _ _ _ _ h']
      rfl

end ClassInterpretation
end Mereology
