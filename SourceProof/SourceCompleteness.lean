import Mereology.OperationalSentence
import Mereology.KelleyMorseAxioms
import Mereology.OperationalEquiInterpretability
import Foundation.FirstOrder.LK.Completeness

namespace Mereology.KelleyMorse

open FFL FFL.FirstOrder

/-- Relation symbols for the single-sorted presentation used by the
first-order completeness theorem. Each original sort has its own guard. -/
inductive SourceRelation : Nat → Type
  | sort (s : Kind) : SourceRelation 1
  | eq : SourceRelation 2
  | mem : SourceRelation 2
  | inClass : SourceRelation 2

@[reducible] def sourceLanguage : Language where
  Func := fun _ => Empty
  Rel := SourceRelation

instance : sourceLanguage.Eq := ⟨SourceRelation.eq⟩

private abbrev SourceFormula (n : Nat) := Semisentence sourceLanguage n

private def sourceUnary (s : Kind) (i : Fin n) : SourceFormula n :=
  .rel (.sort s) ![.bvar i]

private def sourceBinary (r : SourceRelation 2) (i j : Fin n) : SourceFormula n :=
  .rel r ![.bvar i, .bvar j]

/-- Erase sorts while guarding each binder by the predicate for its sort. -/
def compileSource : ClassFormula Γ → SourceFormula Γ.length
  | .falsum => .falsum
  | .setEq i j | .classEq i j => sourceBinary .eq i.index j.index
  | .setMem i j => sourceBinary .mem i.index j.index
  | .classMem i j => sourceBinary .inClass i.index j.index
  | .conj p q => .and (compileSource p) (compileSource q)
  | .disj p q => .or (compileSource p) (compileSource q)
  | .imp p q => compileSource p 🡒 compileSource q
  | .iff p q => compileSource p 🡘 compileSource q
  | .neg p => ∼ compileSource p
  | .all s p => ∀¹[sourceUnary s 0] compileSource p
  | .ex s p => ∃¹[sourceUnary s 0] compileSource p

private def hasSort {M : Type} [Tarski.Structure sourceLanguage M] (s : Kind) (x : M) : Prop :=
  Tarski.Structure.rel (L := sourceLanguage) (.sort s) ![x]

private def decodeSource (M : Type) [Tarski.Structure sourceLanguage M] :
    TwoSortedModel {x : M // hasSort .set x} {x : M // hasSort .class x} where
  mem x y := Tarski.Structure.rel (L := sourceLanguage) .mem ![x.val, y.val]
  inClass x y := Tarski.Structure.rel (L := sourceLanguage) .inClass ![x.val, y.val]

private def kindValue {M : Type} [Tarski.Structure sourceLanguage M] :
    (s : Kind) → (decodeSource M).domain s → M
  | .set, x => x.val
  | .class, x => x.val

private def kindElement {M : Type} [Tarski.Structure sourceLanguage M] :
    (s : Kind) → (x : M) → hasSort s x → (decodeSource M).domain s
  | .set, x, hx => ⟨x, hx⟩
  | .class, x, hx => ⟨x, hx⟩

private theorem kindValue_hasSort {M : Type} [Tarski.Structure sourceLanguage M]
    (s : Kind) (x : (decodeSource M).domain s) : hasSort s (kindValue s x) := by
  cases s <;> exact x.property

private theorem kindValue_kindElement {M : Type} [Tarski.Structure sourceLanguage M]
    (s : Kind) (x : M) (hx : hasSort s x) : kindValue s (kindElement s x hx) = x := by
  cases s <;> rfl

private def flattenVal {M : Type} [Tarski.Structure sourceLanguage M]
    (v : (decodeSource M).Valuation Γ) (i : Fin Γ.length) : M :=
  let ⟨s, j⟩ := Variable.fromIndex Γ i
  kindValue s (v s j)

private theorem flattenVal_index {M : Type} [Tarski.Structure sourceLanguage M]
    (v : (decodeSource M).Valuation Γ) (j : Variable s Γ) :
    flattenVal v j.index = kindValue s (v s j) := by
  unfold flattenVal
  rw [Variable.fromIndex_index]

private theorem flattenVal_push {M : Type} [Tarski.Structure sourceLanguage M]
    (v : (decodeSource M).Valuation Γ) (x : (decodeSource M).domain s) :
    flattenVal (v.push x) = kindValue s x :> flattenVal v := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [flattenVal, Variable.fromIndex, Fin.cases_succ, Matrix.cons_val_succ]
  cases Variable.fromIndex Γ j
  rfl

private theorem readUnary {M : Type} [Tarski.Structure sourceLanguage M]
    (b : Fin n → M) (i : Fin n) (s : Kind) :
    Semiformula.Evalb b (sourceUnary s i) ↔ hasSort s (b i) := by
  simp [sourceUnary, hasSort, Matrix.fun_eq_vec_one]

private theorem readBinary {M : Type} [Tarski.Structure sourceLanguage M]
    (b : Fin n → M) (i j : Fin n) (r : SourceRelation 2) :
    Semiformula.Evalb b (sourceBinary r i j) ↔
      Tarski.Structure.rel (L := sourceLanguage) r ![b i, b j] := by
  simp [sourceBinary, Matrix.fun_eq_vec_two]

private theorem readEquality {M : Type} [Tarski.Structure sourceLanguage M]
    [Tarski.Structure.Eq sourceLanguage M] (x y : M) :
    Tarski.Structure.rel (L := sourceLanguage) .eq ![x, y] ↔ x = y := by
  exact Tarski.Structure.Eq.eq (L := sourceLanguage) x y

private theorem compileSource_correct {M : Type} [Tarski.Structure sourceLanguage M]
    [Tarski.Structure.Eq sourceLanguage M] (p : ClassFormula Γ)
    (v : (decodeSource M).Valuation Γ) :
    Semiformula.Evalb (flattenVal v) (compileSource p) ↔ p.holds (decodeSource M) v := by
  induction p with
  | falsum => exact Iff.rfl
  | setEq i j | classEq i j =>
    simp only [compileSource, readBinary, flattenVal_index, readEquality, ClassFormula.holds]
    exact Subtype.ext_iff.symm
  | setMem i j | classMem i j =>
    simp only [compileSource, readBinary, flattenVal_index, ClassFormula.holds]
    exact Iff.rfl
  | conj p q hp hq => exact and_congr (hp v) (hq v)
  | disj p q hp hq => exact or_congr (hp v) (hq v)
  | imp p q hp hq => simpa [compileSource, ClassFormula.holds] using imp_congr (hp v) (hq v)
  | iff p q hp hq => simpa [compileSource, ClassFormula.holds] using iff_congr (hp v) (hq v)
  | neg p hp => simpa [compileSource, ClassFormula.holds] using not_congr (hp v)
  | all s p ih =>
    simp only [compileSource, Semiformula.eval_ball, readUnary, Matrix.cons_val_zero, ClassFormula.holds]
    constructor
    · intro h x
      exact (ih (v.push x)).mp
        (flattenVal_push v x ▸ h (kindValue s x) (kindValue_hasSort s x))
    · intro h x hx
      let a := kindElement s x hx
      have e := flattenVal_push v a
      rw [kindValue_kindElement] at e
      exact e ▸ (ih (v.push a)).mpr (h a)
  | ex s p ih =>
    simp only [compileSource, Semiformula.eval_bexs, readUnary, Matrix.cons_val_zero, ClassFormula.holds]
    constructor
    · rintro ⟨x, hx, h⟩
      let a := kindElement s x hx
      have e := flattenVal_push v a
      rw [kindValue_kindElement] at e
      exact ⟨a, (ih (v.push a)).mp (e ▸ h)⟩
    · rintro ⟨x, hx⟩
      exact ⟨kindValue s x, kindValue_hasSort s x, flattenVal_push v x ▸ (ih (v.push x)).mpr hx⟩

/-- The classical source theory in the language of the checked LK calculus. -/
def sourceTheory : FFL.FirstOrder.Theory sourceLanguage :=
  𝗘𝗤 sourceLanguage ∪ {q | ∃ p, Axiom p ∧ q = compileSource p}

instance : 𝗘𝗤 sourceLanguage ⪯ sourceTheory :=
  FFL.Entailment.Axiomatized.le_of_subset (fun _ h => Or.inl h)

/-- The source consistency predicate asserts nonderivability in LK. -/
def SourceConsistent : Prop := sourceTheory ⊬ (⊥ : Sentence sourceLanguage)

/-- Completeness for the explicit KM and Global Choice source sentences. -/
theorem source_model (h : SourceConsistent) :
    ∃ (U Cl : Type) (N : TwoSortedModel U Cl), KelleyMorse N ∧ N.GlobalChoice := by
  have hs := FFL.FirstOrder.Theory.small_satisfiable_of_consistent
    (FFL.Entailment.Consistent.of_unprovable h)
  obtain ⟨M, hne, hstr, heq, hM⟩ := satisfiable_iff_eq.mp hs
  have hall (p : ClassFormula []) (hp : Axiom p) : p.holds (decodeSource M) (decodeSource M).noParams := by
    have hq : compileSource p ∈ sourceTheory := Or.inr ⟨p, hp, rfl⟩
    have ev := models_iff.mp (models_theory_iff.mp hM _ hq)
    apply (compileSource_correct p (decodeSource M).noParams).mp
    have he : flattenVal (decodeSource M).noParams = ![] := by
      funext i
      exact Fin.elim0 i
    exact he.symm ▸ ev
  exact ⟨_, _, decodeSource M, axioms_iff.mp hall⟩

/-- Syntactic relative consistency from Kelley–Morse with represented
Global Choice to the finite-tree paired theory with internal ED. -/
theorem finite_tree_relative_consistency (h : SourceConsistent) :
    Paired.SyntacticallyConsistent Paired.Axiom := by
  obtain ⟨_, _, _, T, hGC⟩ := source_model h
  exact T.finite_tree_axiom_consistency hGC

/-- The explicit source calculus proves relative consistency of the paired
base plus the original four-operation ON. -/
theorem finite_tree_operational_relative_consistency (h : SourceConsistent) :
    Paired.SyntacticallyConsistent Paired.OperationalAxiom := by
  obtain ⟨_, _, _, T, hGC⟩ := source_model h
  exact T.finite_tree_operational_consistency hGC

@[instance_reducible] private def encodeSource {U Cl : Type} (N : TwoSortedModel U Cl) :
    Tarski.Structure sourceLanguage (U ⊕ Cl) where
  func _ f := Empty.elim f
  rel
    | _, .sort .set, xs => ∃ x, xs 0 = Sum.inl x
    | _, .sort .class, xs => ∃ x, xs 0 = Sum.inr x
    | _, .eq, xs => xs 0 = xs 1
    | _, .mem, xs => ∃ a b, xs 0 = Sum.inl a ∧ xs 1 = Sum.inl b ∧ N.mem a b
    | _, .inClass, xs => ∃ a b, xs 0 = Sum.inl a ∧ xs 1 = Sum.inr b ∧ N.inClass a b

private def embedSource {U Cl : Type} {N : TwoSortedModel U Cl} :
    (s : Kind) → N.domain s → U ⊕ Cl
  | .set => Sum.inl
  | .class => Sum.inr

private def encodeVal {U Cl : Type} {N : TwoSortedModel U Cl}
    (v : N.Valuation Γ) (i : Fin Γ.length) : U ⊕ Cl :=
  let ⟨s, j⟩ := Variable.fromIndex Γ i
  embedSource s (v s j)

private theorem encodeVal_index {U Cl : Type} {N : TwoSortedModel U Cl}
    (v : N.Valuation Γ) (j : Variable s Γ) :
    encodeVal v j.index = embedSource s (v s j) := by
  unfold encodeVal
  rw [Variable.fromIndex_index]

private theorem encodeVal_push {U Cl : Type} {N : TwoSortedModel U Cl}
    (v : N.Valuation Γ) (x : N.domain s) :
    encodeVal (v.push x) = embedSource s x :> encodeVal v := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [encodeVal, Variable.fromIndex, Fin.cases_succ, Matrix.cons_val_succ]
  cases Variable.fromIndex Γ j
  rfl

private theorem encodeSource_correct {U Cl : Type} {N : TwoSortedModel U Cl}
    (p : ClassFormula Γ) (v : N.Valuation Γ) :
    @Semiformula.Evalb _ _ _ (encodeSource N) (encodeVal v) (compileSource p) ↔ p.holds N v := by
  letI inst := encodeSource N
  change Semiformula.Evalb (encodeVal v) (compileSource p) ↔ _
  induction p with
  | falsum => exact Iff.rfl
  | setEq i j =>
    rw [compileSource, readBinary, encodeVal_index, encodeVal_index]
    change ((Sum.inl (v .set i) : U ⊕ Cl) = Sum.inl (v .set j)) ↔ _
    exact Sum.inl.inj_iff
  | classEq i j =>
    rw [compileSource, readBinary, encodeVal_index, encodeVal_index]
    change ((Sum.inr (v .class i) : U ⊕ Cl) = Sum.inr (v .class j)) ↔ _
    exact Sum.inr.inj_iff
  | setMem i j =>
    rw [compileSource, readBinary, encodeVal_index, encodeVal_index]
    change (∃ a b, Sum.inl (v .set i) = (Sum.inl a : U ⊕ Cl) ∧
      Sum.inl (v .set j) = Sum.inl b ∧ N.mem a b) ↔ N.mem (v .set i) (v .set j)
    constructor
    · rintro ⟨a,b,ha,hb,hm⟩
      exact (Sum.inl.inj ha).symm ▸ (Sum.inl.inj hb).symm ▸ hm
    · intro hm
      exact ⟨_,_,rfl,rfl,hm⟩
  | classMem i j =>
    rw [compileSource, readBinary, encodeVal_index, encodeVal_index]
    change (∃ a b, Sum.inl (v .set i) = (Sum.inl a : U ⊕ Cl) ∧
      Sum.inr (v .class j) = Sum.inr b ∧ N.inClass a b) ↔ N.inClass (v .set i) (v .class j)
    constructor
    · rintro ⟨a,b,ha,hb,hm⟩
      exact (Sum.inl.inj ha).symm ▸ (Sum.inr.inj hb).symm ▸ hm
    · intro hm
      exact ⟨_,_,rfl,rfl,hm⟩
  | conj p q hp hq => exact and_congr (hp v) (hq v)
  | disj p q hp hq => exact or_congr (hp v) (hq v)
  | imp p q hp hq => simpa [compileSource, ClassFormula.holds] using imp_congr (hp v) (hq v)
  | iff p q hp hq => simpa [compileSource, ClassFormula.holds] using iff_congr (hp v) (hq v)
  | neg p hp => simpa [compileSource, ClassFormula.holds] using not_congr (hp v)
  | all s p ih =>
    simp only [compileSource, Semiformula.eval_ball, readUnary, Matrix.cons_val_zero, ClassFormula.holds]
    have guard (y : U ⊕ Cl) : hasSort s y ↔ ∃ x : N.domain s, y = embedSource s x := by
      cases s <;> rfl
    constructor
    · intro h x
      exact (ih (v.push x)).mp (encodeVal_push v x ▸ h _ ((guard _).mpr ⟨x,rfl⟩))
    · intro h y hy
      obtain ⟨x, rfl⟩ := (guard y).mp hy
      exact encodeVal_push v x ▸ (ih (v.push x)).mpr (h x)
  | ex s p ih =>
    simp only [compileSource, Semiformula.eval_bexs, readUnary, Matrix.cons_val_zero, ClassFormula.holds]
    have guard (y : U ⊕ Cl) : hasSort s y ↔ ∃ x : N.domain s, y = embedSource s x := by
      cases s <;> rfl
    constructor
    · rintro ⟨y, hy, h⟩
      obtain ⟨x, rfl⟩ := (guard y).mp hy
      exact ⟨x, (ih (v.push x)).mp (encodeVal_push v x ▸ h)⟩
    · rintro ⟨x, h⟩
      exact ⟨_, (guard _).mpr ⟨x,rfl⟩, encodeVal_push v x ▸ (ih (v.push x)).mpr h⟩

/-- Soundness for the exact guarded KM and represented Global Choice theory. -/
theorem source_consistent_of_model {U Cl : Type} (N : TwoSortedModel U Cl)
    (hU : Nonempty U) (hA : ∀ p : ClassFormula [], Axiom p → p.holds N N.noParams) :
    SourceConsistent := by
  letI : Nonempty (U ⊕ Cl) := hU.map Sum.inl
  letI := encodeSource N
  letI : Tarski.Structure.Eq sourceLanguage (U ⊕ Cl) := ⟨fun _ _ => Iff.rfl⟩
  letI : (U ⊕ Cl)↓[sourceLanguage] ⊧* sourceTheory := ⟨by
    intro p hp
    rcases hp with he | ⟨q,hq,rfl⟩
    · exact models_theory_iff.mp (Tarski.Structure.Eq.models_eq sourceLanguage (U ⊕ Cl)) _ he
    · apply models_iff.mpr
      have h := (encodeSource_correct q N.noParams).mpr (hA q hq)
      have e : encodeVal N.noParams = ![] := by
        funext i
        exact Fin.elim0 i
      change Semiformula.Evalb ![] (compileSource q)
      exact e ▸ h⟩
  exact unprovable_of_countermodel (M := U ⊕ Cl) (T := sourceTheory) (fun h => models_iff.mp h)

/-- The reverse interpretation followed by LK soundness. -/
theorem source_consistency_of_operational_model {D : Type} {M : Paired.Structure D}
    (T : Paired.OperationalTheory M) : SourceConsistent := by
  obtain ⟨d, hd, h⟩ := Paired.operational_equi_interpretability.2 T
  let N := (Paired.CoreRestriction.core T.toBaseTheory).quotientModel hd
  have hA (p : ClassFormula []) (hp : Axiom p) : p.holds N N.noParams := (h p hp).1
  obtain ⟨x, _⟩ := (axioms_iff.mp hA).1.empty
  exact source_consistent_of_model N ⟨x⟩ hA

/-- Source syntactic consistency is equivalent to existence of an
operational paired model. The reverse syntactic implication additionally
requires completeness of the paired natural-deduction calculus. -/
theorem source_consistent_iff_operational_model :
    SourceConsistent ↔
      ∃ (D : Type) (M : Paired.Structure D), Paired.OperationalTheory M := by
  constructor
  · intro h
    obtain ⟨_, _, _, T, hGC⟩ := source_model h
    exact T.finite_tree_operational hGC
  · rintro ⟨_, M, T⟩
    exact source_consistency_of_operational_model (M := M) T

end Mereology.KelleyMorse
