import Mereology.AmbientTransitive
import Mereology.RepresentedProfiles

namespace Mereology

universe u v
variable {U Cl : Type u} {D : Type v} {N : TwoSortedModel U Cl} {M : LanguageStructure D}

namespace ClassInterpretation

open ClassTemplate

variable (J : ClassInterpretation N M)

private def readTerm (v : Fin n → Argument N Γ .class) : OpenTerm D n → Argument N Γ .class
  | .var i => v i
  | .param a => .inr (J.repr a)

private def bind (v : Fin n → Argument N Γ .class) :
    Fin (n+1) → Argument N (.class :: Γ) .class :=
  extend (.inl .zero) (fun i => (v i).shift .class)

/-- Translate a mereological open formula using the represented object
domain. Free coordinates may be class variables in a mixed context. -/
def openFormula (v : Fin n → Argument N Γ .class) : OpenFormula D n → ClassTemplate N Γ
  | .falsum => .atom .falsum
  | .equal a b => (ClassTemplate.atom (.classEq .zero (.succ .zero))).binaryArgs
      (J.readTerm v a) (J.readTerm v b)
  | .part a b => J.part.binaryArgs (J.readTerm v a) (J.readTerm v b)
  | .labels a b => J.labels.binaryArgs (J.readTerm v a) (J.readTerm v b)
  | .conj a b => (openFormula v a).conj (openFormula v b)
  | .disj a b => (openFormula v a).disj (openFormula v b)
  | .imp a b => (openFormula v a).imp (openFormula v b)
  | .iff a b => (openFormula v a).iff (openFormula v b)
  | .neg a => (openFormula v a).neg
  | .all a => ((J.domain.at1 .zero).imp (openFormula (bind v) a)).all .class
  | .ex a => ((J.domain.at1 .zero).conj (openFormula (bind v) a)).ex .class

private theorem readTerm_correct (v : Fin n → Argument N Γ .class)
    (w : N.Valuation Γ) (d : Fin n → D) (h : ∀ i, (v i).read w = J.repr (d i))
    (a : OpenTerm D n) : (J.readTerm v a).read w = J.repr (a.eval d) := by
  cases a with
  | var i => exact h i
  | param x => rfl

private theorem bind_correct (v : Fin n → Argument N Γ .class)
    (w : N.Valuation Γ) (d : Fin n → D) (h : ∀ i, (v i).read w = J.repr (d i))
    (a : D) (i : Fin (n+1)) :
    (bind v i).read (w.push (s := .class) (J.repr a)) = J.repr (extend a d i) := by
  refine Fin.cases ?_ (fun i => ?_) i
  · rfl
  · rw [bind,extend_succ,extend_succ,Argument.read_shift,h]

theorem openFormula_correct (p : OpenFormula D n) (v : Fin n → Argument N Γ .class)
    (w : N.Valuation Γ) (d : Fin n → D) (h : ∀ i, (v i).read w = J.repr (d i)) :
    (J.openFormula v p).holds w ↔ p.eval M d := by
  induction p generalizing Γ with
  | falsum => simp only [openFormula,holds_atom,ClassFormula.holds,OpenFormula.eval]
  | equal a b =>
    simp only [openFormula,holds_binaryArgs,J.readTerm_correct v w d h,holds_atom,
      ClassFormula.holds,TwoSortedModel.Valuation.push,OpenFormula.eval]
    exact ⟨J.injective,congrArg J.repr⟩
  | part a b =>
    simpa only [openFormula,holds_binaryArgs,J.readTerm_correct v w d h,OpenFormula.eval] using
      J.part_correct (a.eval d) (b.eval d)
  | labels a b =>
    simpa only [openFormula,holds_binaryArgs,J.readTerm_correct v w d h,OpenFormula.eval] using
      J.labels_correct (a.eval d) (b.eval d)
  | conj a b h₁ h₂ | disj a b h₁ h₂ | imp a b h₁ h₂ | iff a b h₁ h₂ =>
    simp only [openFormula,holds_conj,holds_disj,holds_imp,holds_iff,OpenFormula.eval,
      h₁ _ _ d h,h₂ _ _ d h]
  | neg a ih => simp only [openFormula,holds_neg,OpenFormula.eval,ih _ _ d h]
  | all a ih =>
    simp only [openFormula,holds_all,holds_imp,holds_at1,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain,J.domain_correct,OpenFormula.eval]
    constructor
    · intro h' x
      exact (ih _ _ (extend x d) (J.bind_correct v w d h x)).mp (h' (J.repr x) ⟨x,rfl⟩)
    · rintro h' _ ⟨x,rfl⟩
      exact (ih _ _ (extend x d) (J.bind_correct v w d h x)).mpr (h' x)
  | ex a ih =>
    simp only [openFormula,holds_ex,holds_conj,holds_at1,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain,J.domain_correct,OpenFormula.eval]
    constructor
    · rintro ⟨_,⟨x,rfl⟩,hp⟩
      exact ⟨x,(ih _ _ (extend x d) (J.bind_correct v w d h x)).mp hp⟩
    · rintro ⟨x,hp⟩
      exact ⟨J.repr x,⟨x,rfl⟩,(ih _ _ (extend x d) (J.bind_correct v w d h x)).mpr hp⟩

end ClassInterpretation
end Mereology
