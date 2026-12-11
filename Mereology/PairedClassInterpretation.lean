import Mereology.ReverseFormula
import Mereology.RepresentedCoding
import Mereology.PairedTheory

namespace Mereology

universe u v
variable {U Cl : Type u} {D : Type v} {N : TwoSortedModel U Cl}

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1

namespace ClassTemplate

def ternaryArgs (p : ClassTemplate N [.class,.class,.class])
    (a b c : Argument N Γ .class) : ClassTemplate N Γ :=
  (((p.at3 (Γ := .class :: .class :: .class :: Γ) v0 v1 v2).argument ((a.shift .class).shift .class)).argument (b.shift .class)).argument c

@[simp] theorem holds_ternaryArgs (p : ClassTemplate N [.class,.class,.class])
    (a b c : Argument N Γ .class) (v : N.Valuation Γ) :
    (p.ternaryArgs a b c).holds v ↔ p.holds (val3 N (a.read v) (b.read v) (c.read v)) := by
  simp only [ternaryArgs,holds_argument,holds_at3,val3]
  let vc := v.push (c.read v)
  let vb := vc.push ((b.shift .class).read vc)
  change p.holds (val3 N (((a.shift .class).shift .class).read vb)
    ((b.shift .class).read vc) (c.read v)) ↔ _
  dsimp only [vb,vc]
  rw [Argument.read_shift,Argument.read_shift,Argument.read_shift]
  rfl

end ClassTemplate

namespace Paired

/-- A class interpretation of the paired aggregate language. -/
structure ClassPairInterpretation (N : TwoSortedModel U Cl) (M : Structure D)
    extends ClassInterpretation N M.toLanguageStructure where
  pair : ClassTemplate N [.class,.class,.class]
  pair_correct : ∀ a b c, pair.holds (ClassTemplate.val3 N (repr a) (repr b) (repr c)) ↔ M.pair a b c

namespace ClassPairInterpretation

variable {M : Structure D} (E : ClassPairInterpretation N M)

private def rebind (v : Nat → ClassTemplate.Argument N Γ .class) (i : Nat) :
    Nat → ClassTemplate.Argument N (.class :: Γ) .class :=
  assign (fun j => (v j).shift .class) i (.inl v0)

def translate (v : Nat → ClassTemplate.Argument N Γ .class) : Formula → ClassTemplate N Γ
  | .equal i j => (ClassTemplate.atom (.classEq v0 v1)).binaryArgs (v i) (v j)
  | .part i j => E.part.binaryArgs (v i) (v j)
  | .labels i j => E.labels.binaryArgs (v i) (v j)
  | .pair i j k => E.pair.ternaryArgs (v i) (v j) (v k)
  | .conj p q => (translate v p).conj (translate v q)
  | .neg p => (translate v p).neg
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
  | pair i j k =>
    simpa only [translate, ClassTemplate.holds_ternaryArgs, hv, Formula.realize] using
      E.pair_correct (d i) (d j) (d k)
  | conj p q hp hq =>
    simp only [translate,ClassTemplate.holds_conj,Formula.realize,hp _ _ _ hv,hq _ _ _ hv]
  | neg p hp =>
    simp only [translate,ClassTemplate.holds_neg,Formula.realize,hp _ _ _ hv]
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

end ClassPairInterpretation
end Paired
end Mereology
