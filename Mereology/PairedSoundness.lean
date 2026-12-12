import Mereology.AmbientED
import Mereology.SetFormulas

namespace Mereology.Paired

universe u

namespace Formula

def Free (i : Nat) : Formula → Prop
  | .equal a b | .part a b | .labels a b => i = a ∨ i = b
  | .pair a b c => i = a ∨ i = b ∨ i = c
  | .neg p => p.Free i
  | .conj p q => p.Free i ∨ q.Free i
  | .ex a p => i ≠ a ∧ p.Free i

theorem realize_congr {D : Type u} (M : Structure D) (f : Formula) (v w : Nat → D)
    (h : ∀ i, f.Free i → v i = w i) : f.realize M v ↔ f.realize M w := by
  induction f generalizing v w with
  | equal a b | part a b | labels a b =>
    simp only [realize, h a (Or.inl rfl), h b (Or.inr rfl)]
  | pair a b c =>
    simp only [realize,h a (Or.inl rfl),h b (Or.inr (Or.inl rfl)),h c (Or.inr (Or.inr rfl))]
  | neg p ih => exact not_congr (ih v w h)
  | conj p q ihp ihq =>
    exact and_congr (ihp v w (fun i hi => h i (Or.inl hi))) (ihq v w (fun i hi => h i (Or.inr hi)))
  | ex a p ih =>
    exact exists_congr fun x => ih _ _ (fun i hi => by
      by_cases e : i = a
      · subst i
        simp
      · simp only [assign_other _ _ _ _ e,h i ⟨e,hi⟩])

private def replace (x y i : Nat) : Nat := if i = x then y else i

/-- Capture-free variable substitution. A shadowing binder stops
substitution. A binder at the replacement variable must be renamed
before substitution can pass through it. -/
inductive Substitution (x y : Nat) : Formula → Formula → Prop
  | equal : Substitution x y (.equal a b) (.equal (replace x y a) (replace x y b))
  | part : Substitution x y (.part a b) (.part (replace x y a) (replace x y b))
  | labels : Substitution x y (.labels a b) (.labels (replace x y a) (replace x y b))
  | pair : Substitution x y (.pair a b c) (.pair (replace x y a) (replace x y b) (replace x y c))
  | neg : Substitution x y p q → Substitution x y (.neg p) (.neg q)
  | conj : Substitution x y p p' → Substitution x y q q' → Substitution x y (.conj p q) (.conj p' q')
  | shadow : Substitution x y (.ex x p) (.ex x p)
  | ex : a ≠ x → a ≠ y → Substitution x y p q → Substitution x y (.ex a p) (.ex a q)

theorem Substitution.realize_iff {D : Type u} (M : Structure D) {f g : Formula}
    {x y : Nat} (h : Substitution x y f g) (v : Nat → D) :
    g.realize M v ↔ f.realize M (assign v x (v y)) := by
  have read (a : Nat) (v : Nat → D) : v (replace x y a) = assign v x (v y) a := by
    by_cases e : a = x <;> simp [replace,assign,e]
  induction h generalizing v with
  | equal | part | labels | pair => simp only [realize,read]
  | neg _ ih => exact not_congr (ih v)
  | conj _ _ ih ih' => exact and_congr (ih v) (ih' v)
  | shadow =>
    apply exists_congr
    intro d
    have he : assign (assign v x (v y)) x d = assign v x d := by
      funext a
      by_cases e : a = x <;> simp [assign,e]
    rw [he]
  | @ex a p q hax hay _ ih =>
    apply exists_congr
    intro d
    have he : assign (assign v a d) x (assign v a d y) = assign (assign v x (v y)) a d := by
      funext b
      have hab : y ≠ a := Ne.symm hay
      by_cases ex : b = x <;> by_cases ea : b = a <;> simp_all [assign]
    exact (ih (assign v a d)).trans (he ▸ Iff.rfl)

/-- A fixed contradictory sentence. -/
def falsum : Formula := .neg (.equal 0 0)

end Formula

/-- Classical first-order natural deduction in the paired language.
Proofs may use an arbitrary collection of nonlogical axioms. -/
inductive Derives (Axioms : Formula → Prop) : List Formula → Formula → Prop
  | hyp : f ∈ Γ → Derives Axioms Γ f
  | axiomRule : Axioms f → Derives Axioms Γ f
  | conjIntro : Derives Axioms Γ p → Derives Axioms Γ q → Derives Axioms Γ (.conj p q)
  | conjLeft : Derives Axioms Γ (.conj p q) → Derives Axioms Γ p
  | conjRight : Derives Axioms Γ (.conj p q) → Derives Axioms Γ q
  | negIntro : Derives Axioms (p :: Γ) .falsum → Derives Axioms Γ (.neg p)
  | contradiction : Derives Axioms Γ p → Derives Axioms Γ (.neg p) → Derives Axioms Γ .falsum
  | classicalRule : Derives Axioms (.neg p :: Γ) .falsum → Derives Axioms Γ p
  | reflexivity : Derives Axioms Γ (.equal i i)
  | equality : Formula.Substitution i j p q → Derives Axioms Γ (.equal i j) →
      Derives Axioms Γ p → Derives Axioms Γ q
  | exIntro : Formula.Substitution i j p q → Derives Axioms Γ q → Derives Axioms Γ (.ex i p)
  | exElim : (∀ f ∈ Γ, ¬ f.Free i) → (¬ q.Free i) →
      Derives Axioms Γ (.ex i p) → Derives Axioms (p :: Γ) q → Derives Axioms Γ q

theorem Derives.sound {D : Type u} (M : Structure D) {Axioms : Formula → Prop}
    (hA : ∀ f, Axioms f → ∀ w, f.realize M w)
    {Γ : List Formula} {f : Formula} (h : Derives Axioms Γ f) (v : Nat → D)
    (hv : ∀ p ∈ Γ, p.realize M v) : f.realize M v := by
  have falseEval (v : Nat → D) : ¬ Formula.falsum.realize M v := fun h => h rfl
  induction h generalizing v with
  | hyp h => exact hv _ h
  | axiomRule h => exact hA _ h v
  | conjIntro _ _ ih ih' => exact ⟨ih v hv,ih' v hv⟩
  | conjLeft _ ih => exact (ih v hv).1
  | conjRight _ ih => exact (ih v hv).2
  | negIntro _ ih =>
    intro h
    exact falseEval v (ih v (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact hv _ hp))
  | contradiction _ _ ih ih' => exact ((ih' v hv) (ih v hv)).elim
  | classicalRule _ ih =>
    apply Classical.byContradiction
    intro h
    exact falseEval v (ih v (fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h
      · exact hv _ hp))
  | reflexivity => rfl
  | @equality i j p q Γ hS _ _ hE hP =>
    apply (hS.realize_iff M v).mpr
    have he : ∀ a, v a = assign v i (v j) a := by
      intro a
      by_cases e : a = i
      · subst a
        exact (hE v hv).trans (assign_same ..).symm
      · exact (assign_other _ _ _ _ e).symm
    exact (p.realize_congr M _ _ (fun a _ => he a)).mp (hP v hv)
  | @exIntro i j p q Γ hS _ ih =>
    exact ⟨v j,(hS.realize_iff M v).mp (ih v hv)⟩
  | @exElim Γ i p q hFresh hq _ _ hex helim =>
    obtain ⟨x,hx⟩ := hex v hv
    have ambient (f : Formula) (hf : ¬ f.Free i) :
        f.realize M v ↔ f.realize M (assign v i x) :=
      f.realize_congr M _ _ (fun j hj => (assign_other v i j x (fun (e : j = i) => hf (e ▸ hj))).symm)
    apply (ambient q hq).mpr
    apply helim
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hx
    · exact (ambient f (hFresh f hf)).mp (hv f hf)

def SyntacticallyConsistent (Ax : Formula → Prop) : Prop := ¬ Derives Ax [] .falsum

/-- A model supplies syntactic consistency for every first-order
presentation whose axiom sentences it satisfies. -/
theorem syntactic_consistency_of_nonempty_model {D : Type u} (M : Structure D)
    (h : Nonempty D) {Ax : Formula → Prop}
    (hAx : ∀ f, Ax f → ∀ v, f.realize M v) : SyntacticallyConsistent Ax := by
  obtain ⟨d⟩ := h
  intro hProof
  have hFalse := hProof.sound M hAx (fun _ => d) (by simp)
  exact hFalse rfl

theorem syntactic_consistency_of_model {D : Type u} (M : Structure D)
    (h : Theory M) {Ax : Formula → Prop}
    (hAx : ∀ f, Ax f → ∀ v, f.realize M v) : SyntacticallyConsistent Ax :=
  syntactic_consistency_of_nonempty_model M h.inhabited hAx

end Mereology.Paired

namespace Mereology.KelleyMorse

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

/-- The same source enumeration hypothesis as the repository's
parameter-free reverse endpoint also yields the paired model. -/
theorem finite_tree_full_of_definableEnumeration (T : KelleyMorse N)
    (E : DefinableOrdinalEnumeration N) :
    ∃ (D : Type u) (M : Paired.Structure D), Paired.Theory M := by
  let e := E.enumeration T.toAxioms
  exact T.finite_tree_full ⟨e.relation,e.forward,e.backward⟩

/-- The model-existence result implies non-derivability of contradiction
for any syntactic presentation validated by the paired axioms. -/
theorem finite_tree_nonderivability (T : KelleyMorse N) (hGC : N.GlobalChoice)
    (Ax : Paired.Formula → Prop)
    (valid : ∀ {D : Type u} (M : Paired.Structure D), Paired.Theory M →
      ∀ f, Ax f → ∀ v, f.realize M v) : Paired.SyntacticallyConsistent Ax := by
  obtain ⟨D,M,hM⟩ := T.finite_tree_full hGC
  exact Paired.syntactic_consistency_of_model M hM (valid M hM)

end Mereology.KelleyMorse
