import Mereology.ReverseGlobalChoice

namespace Mereology

universe u
variable {U Cl D : Type u} {N : TwoSortedModel U Cl}

open TwoSortedSetAxioms (ClassRelation orderedPairSpec)

/-- Kelley–Morse over ZF, with ordinary class replacement and the
impredicative comprehension schema. Global Choice is separate. -/
structure KelleyMorse (N : TwoSortedModel U Cl) : Prop where
  empty : ∃ x, ∀ z, ¬ N.mem z x
  extensionality : ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y
  pairing : ∀ x y, ∃ z, ∀ a, N.mem a z ↔ a = x ∨ a = y
  union : ∀ x, ∃ y, ∀ z, N.mem z y ↔ ∃ w, N.mem w x ∧ N.mem z w
  power : ∀ x, ∃ y, ∀ z, N.mem z y ↔ ∀ w, N.mem w z → N.mem w x
  infinity : ∃ x, N.InductiveSet x
  foundation : ∀ x, (∃ y, N.mem y x) → ∃ y, N.mem y x ∧
    ∀ z, N.mem z x → ¬ N.mem z y
  classExtensionality : ∀ a b, (∀ x, N.inClass x a ↔ N.inClass x b) → a = b
  comprehension : ∀ {Γ} (p : ClassFormula (.set :: Γ)) (v : N.Valuation Γ),
    ∃ c, ∀ x, N.inClass x c ↔ p.holds N (v.push (s := .set) x)
  classReplacement : ∀ (c : Cl) (a : U),
    (∀ x, N.mem x a → ∃ y, ClassRelation N c x y) →
    (∀ x y z, N.mem x a → ClassRelation N c x y → ClassRelation N c x z → y = z) →
    ∃ b, ∀ y, N.mem y b ↔ ∃ x, N.mem x a ∧ ClassRelation N c x y

namespace KelleyMorse

theorem ofAxioms (T : TwoSortedSetAxioms N) : KelleyMorse N where
  empty := T.empty
  extensionality := T.extensionality
  pairing := T.pairing
  union := T.union
  power := T.power
  infinity := T.infinity
  foundation := T.foundation
  classExtensionality := T.classExtensionality
  comprehension := T.comprehension
  classReplacement := T.classReplacement

private def graphMap : VariableMap (.set :: .set :: Γ) (.set :: .set :: .set :: Γ) :=
  fun _ i => match i with
  | .zero => .succ .zero
  | .succ .zero => .zero
  | .succ (.succ j) => j.succ.succ.succ

private def graphSpec (p : ClassFormula (.set :: .set :: Γ)) : ClassFormula (.set :: Γ) :=
  .ex .set (.ex .set (.conj (orderedPairSpec (.succ (.succ .zero)) (.succ .zero) .zero)
    (p.rename graphMap)))

private theorem graphSpec_correct (p : ClassFormula (.set :: .set :: Γ))
    (v : N.Valuation Γ) (z : U) :
    (graphSpec p).holds N (v.push (s := .set) z) ↔ ∃ x y, N.OrderedPair z x y ∧
      p.holds N ((v.push (s := .set) y).push (s := .set) x) := by
  simp only [graphSpec,ClassFormula.holds,TwoSortedModel.domain,ClassFormula.holds_rename]
  have h (x y : U) : (((v.push (s := .set) z).push (s := .set) x).push (s := .set) y).pull
      graphMap = (v.push (s := .set) y).push (s := .set) x := by
    funext s i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  refine exists_congr fun x => exists_congr fun y => ?_
  rw [h]
  exact Iff.rfl

theorem replacement (T : KelleyMorse N) (p : ClassFormula (.set :: .set :: Γ))
    (v : N.Valuation Γ) (a : U)
    (ht : ∀ x, N.mem x a → ∃ y, p.holds N ((v.push (s := .set) y).push (s := .set) x))
    (hu : ∀ x y z, N.mem x a → p.holds N ((v.push (s := .set) y).push (s := .set) x) →
      p.holds N ((v.push (s := .set) z).push (s := .set) x) → y = z) :
    ∃ b, ∀ y, N.mem y b ↔ ∃ x, N.mem x a ∧
      p.holds N ((v.push (s := .set) y).push (s := .set) x) := by
  obtain ⟨g,hg⟩ := T.comprehension (graphSpec p) v
  have h (x y : U) : ClassRelation N g x y ↔
      p.holds N ((v.push (s := .set) y).push (s := .set) x) := by
    constructor
    · rintro ⟨z,hz,hzg⟩
      obtain ⟨x',y',hp,hp'⟩ := (graphSpec_correct p v z).mp ((hg z).mp hzg)
      obtain ⟨rfl,rfl⟩ := TwoSortedSetAxioms.orderedPair_coordinates_of T.pairing hz hp
      exact hp'
    · intro hp
      obtain ⟨z,hz⟩ := TwoSortedSetAxioms.orderedPair_exists_of T.pairing T.extensionality x y
      exact ⟨z,hz,(hg z).mpr ((graphSpec_correct p v z).mpr ⟨x,y,hz,hp⟩)⟩
  obtain ⟨b,hb⟩ := T.classReplacement g a (fun x hx => (ht x hx).imp fun y => (h x y).mpr)
    (fun x y z hx hy hz => hu x y z hx ((h x y).mp hy) ((h x z).mp hz))
  exact ⟨b,fun y => (hb y).trans (exists_congr fun x => and_congr Iff.rfl (h x y))⟩

theorem separation (T : KelleyMorse N) (p : ClassFormula (.set :: Γ))
    (v : N.Valuation Γ) (a : U) :
    ∃ b, ∀ x, N.mem x b ↔ N.mem x a ∧ p.holds N (v.push (s := .set) x) := by
  classical
  by_cases h : ∃ r, N.mem r a ∧ p.holds N (v.push (s := .set) r)
  · obtain ⟨r,hr,hpr⟩ := h
    let P : ClassTemplate N [.set] := ⟨Γ,p,v⟩
    let choice : ClassTemplate N [.set,.set,.set] :=
      ((P.at1 (.succ .zero)).conj (.atom (.setEq (.succ (.succ .zero)) (.succ .zero)))).disj
        (((P.at1 (.succ .zero)).neg).conj (.atom (.setEq (.succ (.succ .zero)) .zero)))
    let G := choice.fix (s := .set) r
    have he (x y : U) :
        G.formula.holds N ((G.values.push (s := .set) y).push (s := .set) x) ↔
          (p.holds N (v.push (s := .set) x) ∧ y = x) ∨
            (¬ p.holds N (v.push (s := .set) x) ∧ y = r) := by
      suffices G.holds (ClassTemplate.val2 N (s := .set) (t := .set) x y) ↔
          (p.holds N (v.push (s := .set) x) ∧ y = x) ∨
            (¬ p.holds N (v.push (s := .set) x) ∧ y = r) by
        simpa only [ClassTemplate.holds,ClassTemplate.val2,TwoSortedModel.Valuation.push_append,
          TwoSortedModel.Valuation.nil_append] using this
      simp only [G,choice,P,ClassTemplate.holds_fix,ClassTemplate.holds_disj,ClassTemplate.holds_conj,
        ClassTemplate.holds_neg,ClassTemplate.holds_at1,ClassTemplate.holds_atom,
        ClassTemplate.val2,ClassFormula.holds,TwoSortedModel.Valuation.push]
      simp only [ClassTemplate.holds,TwoSortedModel.Valuation.push_append,
        TwoSortedModel.Valuation.nil_append]
    obtain ⟨b,hb⟩ := T.replacement G.formula G.values a (by
      intro x _
      by_cases hx : p.holds N (v.push (s := .set) x)
      · exact ⟨x,(he x x).mpr (Or.inl ⟨hx,rfl⟩)⟩
      · exact ⟨r,(he x r).mpr (Or.inr ⟨hx,rfl⟩)⟩) (by
      intro x y z _ hy hz
      rcases (he x y).mp hy with ⟨hy,e⟩ | ⟨hy,e⟩ <;>
        rcases (he x z).mp hz with ⟨hz,f⟩ | ⟨hz,f⟩
      · exact e.trans f.symm
      · exact (hz hy).elim
      · exact (hy hz).elim
      · exact e.trans f.symm)
    refine ⟨b,?_⟩
    intro y
    constructor
    · intro hy
      obtain ⟨x,hx,hp⟩ := (hb y).mp hy
      rcases (he x y).mp hp with ⟨h,rfl⟩ | ⟨_,rfl⟩
      · exact ⟨hx,h⟩
      · exact ⟨hr,hpr⟩
    · rintro ⟨hy,hp⟩
      exact (hb y).mpr ⟨y,hy,(he y y).mpr (Or.inl ⟨hp,rfl⟩)⟩
  · obtain ⟨b,hb⟩ := T.empty
    exact ⟨b,fun x => ⟨fun hx => (hb x hx).elim,fun hx => (h ⟨x,hx⟩).elim⟩⟩

theorem toAxioms (T : KelleyMorse N) : TwoSortedSetAxioms N where
  empty := T.empty
  extensionality := T.extensionality
  pairing := T.pairing
  union := T.union
  power := T.power
  infinity := T.infinity
  foundation := T.foundation
  classExtensionality := T.classExtensionality
  comprehension := T.comprehension
  separation := T.separation
  replacement := T.replacement

/-- The reverse endpoint with the usual Kelley–Morse axioms and
Global Choice as the only source hypotheses. -/
theorem reverse_model (T : KelleyMorse N) (h : N.GlobalChoice) :
    ∃ (D : Type u) (M : LanguageStructure D), Nonempty (FullTheory M) :=
  ReverseGlobalChoice.reverse_model_of_globalChoice T.toAxioms h

end KelleyMorse

theorem Core.exists_KelleyMorse {M : LanguageStructure D} (T : Core M) :
    ∃ (S C : Type u) (N : TwoSortedModel S C), KelleyMorse N := by
  obtain ⟨S,C,N,h⟩ := T.exists_two_sorted_model
  exact ⟨S,C,N,KelleyMorse.ofAxioms h⟩

end Mereology
