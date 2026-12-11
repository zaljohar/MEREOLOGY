import Mereology.PairedTheory
import Mereology.OpenQuotation

namespace Mereology.Paired

universe u
variable {D : Type u} {M : LanguageStructure D} {P : D → Prop}
variable {K : Structure (Subtype P)}

/-- Syntactic interpretations of the domain and the two changed primitives.
Parthood is inherited from the source structure. -/
structure Translation (M : LanguageStructure D) (K : Structure (Subtype P)) where
  domain : Defined M 1 (fun v => P (v 0))
  labels : OpenFormula D 2
  labels_correct : ∀ a b, labels.eval M (extend a.val (fun _ => b.val)) ↔ K.labels a b
  pair : OpenFormula D 3
  pair_correct : ∀ a b c, pair.eval M (extend a.val (extend b.val (fun _ => c.val))) ↔ K.pair a b c
  part_correct : ∀ a b, M.part a.val b.val ↔ K.part a b

namespace Translation

variable (E : Translation M K)

private def bind (s : Nat → OpenTerm D n) (i : Nat) : Nat → OpenTerm D (n + 1) :=
  assign (fun j => (s j).subst (.var ∘ Fin.succ)) i (.var 0)

def compile (s : Nat → OpenTerm D n) : Formula → OpenFormula D n
  | .equal i j => .equal (s i) (s j)
  | .part i j => .part (s i) (s j)
  | .labels i j => E.labels.subst (extend (s i) (fun _ => s j))
  | .pair i j k => E.pair.subst (extend (s i) (extend (s j) (fun _ => s k)))
  | .neg f => .neg (compile s f)
  | .conj f g => .conj (compile s f) (compile s g)
  | .ex i f => .ex (.conj (E.domain.formula.subst (fun _ => .var 0)) (compile (bind s i) f))

private theorem eval_bind (s : Nat → OpenTerm D n) (v : Fin n → D)
    (i j : Nat) (x : D) :
    (bind s i j).eval (extend x v) = assign (fun k => (s k).eval v) i x j := by
  by_cases h : j = i
  · subst j
    simp [bind, OpenTerm.eval]
  · rw [bind, assign_other _ _ _ _ h, assign_other _ _ _ _ h, OpenTerm.eval_subst]
    rfl

theorem correct (f : Formula) (s : Nat → OpenTerm D n) (v : Fin n → D)
    (w : Nat → Subtype P) (hw : ∀ j, (s j).eval v = (w j).val) :
    (E.compile s f).eval M v ↔ f.realize K w := by
  induction f generalizing n w with
  | equal i j =>
    simp only [compile, OpenFormula.eval, hw, Formula.realize]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  | part i j => simpa only [compile, OpenFormula.eval, hw, Formula.realize] using
      E.part_correct (w i) (w j)
  | labels i j =>
    rw [compile, OpenFormula.eval_subst, Formula.realize, ← E.labels_correct]
    apply Iff.of_eq
    congr 1
    funext t
    refine Fin.cases ?_ (fun k => ?_) t
    · simpa only [extend_zero] using hw i
    · simpa only [extend_succ] using hw j
  | pair i j k =>
    rw [compile, OpenFormula.eval_subst, Formula.realize, ← E.pair_correct]
    apply Iff.of_eq
    congr 1
    funext t
    refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun _ => ?_) l) t
    · simpa only [extend_zero] using hw i
    · simpa only [extend_zero, extend_succ] using hw j
    · simpa only [extend_succ] using hw k
  | neg f ih => simp only [compile, OpenFormula.eval, Formula.realize, ih _ _ _ hw]
  | conj f g ihf ihg =>
    simp only [compile, OpenFormula.eval, Formula.realize, ihf _ _ _ hw, ihg _ _ _ hw]
  | ex i f ih =>
    simp only [compile, OpenFormula.eval, Formula.realize, OpenFormula.eval_subst]
    have hDomain (x : D) :
        E.domain.formula.eval M (fun _ => x) ↔ P x := E.domain.correct _
    change (∃ x, E.domain.formula.eval M (fun _ => x) ∧
      (E.compile (bind s i) f).eval M (extend x v)) ↔ ∃ x, f.realize K (assign w i x)
    have hBody (x : Subtype P) :
        (E.compile (bind s i) f).eval M (extend x.val v) ↔ f.realize K (assign w i x) := by
      apply ih
      intro j
      rw [eval_bind]
      by_cases h : j = i
      · subst j
        simp
      · simp only [assign_other _ _ _ _ h, hw]
    exact ⟨fun ⟨x, hx, hf⟩ =>
      ⟨⟨x, (hDomain x).mp hx⟩, (hBody ⟨x, (hDomain x).mp hx⟩).mp hf⟩,
      fun ⟨x, hx⟩ => ⟨x.val, (hDomain _).mpr x.property, (hBody x).mpr hx⟩⟩

def unary (f : Formula) (v : Nat → Subtype P) : OpenFormula D 1 := by
  classical
  exact E.compile (assign (fun i => .param (v i).val) 0 (.var 0)) f

theorem unary_correct (f : Formula) (v : Nat → Subtype P) (a : Subtype P) :
    (E.unary f v).eval M (fun _ => a.val) ↔ f.realize K (assign v 0 a) := by
  apply E.correct
  intro i
  by_cases h : i = 0 <;> simp [h, OpenTerm.eval]

def binary (f : Formula) (v : Nat → Subtype P) : OpenFormula D 2 := by
  classical
  exact E.compile (assign (assign (fun i => .param (v i).val) 0 (.var 1)) 1 (.var 0)) f

theorem binary_correct (f : Formula) (v : Nat → Subtype P) (a b : Subtype P) :
    (E.binary f v).eval M (extend b.val (fun _ => a.val)) ↔
      f.realize K (assign (assign v 0 a) 1 b) := by
  apply E.correct
  intro i
  by_cases h : i = 1 <;> by_cases h' : i = 0 <;> simp [h, h', OpenTerm.eval] <;> rfl

end Translation

end Mereology.Paired
