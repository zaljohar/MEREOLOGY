import Mereology.PairedSoundness

namespace Mereology.Paired

/-- An auxiliary truth assignment for derivations whose context contains a
formula free at zero. In this restricted class of derivations the rule for
eliminating an existential with binder zero is unavailable. -/
private def blockedTruth : Formula → Prop
  | .equal _ _ => True
  | .part _ _ | .labels _ _ | .pair _ _ _ => False
  | .neg p => ¬ blockedTruth p
  | .conj p q => blockedTruth p ∧ blockedTruth q
  | .ex i p => i = 0 ∨ blockedTruth p

private theorem blocked_substitution {i j : Nat} {p q : Formula}
    (h : Formula.Substitution i j p q) : blockedTruth p ↔ blockedTruth q := by
  induction h with
  | equal | part | labels | pair | shadow => exact Iff.rfl
  | neg _ ih => exact not_congr ih
  | conj _ _ hp hq => exact and_congr hp hq
  | ex _ _ _ ih => exact or_congr Iff.rfl ih

private theorem blocked_sound {Ax : Formula → Prop} {Γ : List Formula} {p : Formula}
    (h : Derives Ax Γ p) (hAx : ∀ f, Ax f → blockedTruth f)
    (hΓ : ∃ f ∈ Γ, f.Free 0) (hv : ∀ f ∈ Γ, blockedTruth f) :
    blockedTruth p := by
  have falseEval : ¬ blockedTruth Formula.falsum := by simp [blockedTruth, Formula.falsum]
  have nextHas (f : Formula) {Γ : List Formula} (hΓ : ∃ f ∈ Γ, f.Free 0) :
      ∃ g ∈ f :: Γ, g.Free 0 := by
    obtain ⟨g,hg,hgFree⟩ := hΓ
    exact ⟨g,List.mem_cons_of_mem _ hg,hgFree⟩
  have nextVal (f : Formula) {Γ : List Formula} (hf : blockedTruth f)
      (hv : ∀ f ∈ Γ, blockedTruth f) : ∀ g ∈ f :: Γ, blockedTruth g := by
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · exact hf
    · exact hv g h
  induction h with
  | hyp h => exact hv _ h
  | axiomRule h => exact hAx _ h
  | conjIntro _ _ ih ih' => exact ⟨ih hΓ hv,ih' hΓ hv⟩
  | conjLeft _ ih => exact (ih hΓ hv).1
  | conjRight _ ih => exact (ih hΓ hv).2
  | negIntro _ ih =>
    intro h
    exact falseEval (ih (nextHas _ hΓ) (nextVal _ h hv))
  | contradiction _ _ ih ih' => exact (ih' hΓ hv (ih hΓ hv)).elim
  | classicalRule _ ih =>
    apply Classical.byContradiction
    intro h
    exact falseEval (ih (nextHas _ hΓ) (nextVal _ h hv))
  | reflexivity => exact trivial
  | equality hsub _ _ _ ih => exact (blocked_substitution hsub).mp (ih hΓ hv)
  | exIntro hsub _ ih => exact Or.inr ((blocked_substitution hsub).mpr (ih hΓ hv))
  | @exElim Γ i p q hFresh _ _ _ ihEx ihElim =>
    have hi : i ≠ 0 := by
      intro e
      subst i
      obtain ⟨f,hf,hfFree⟩ := hΓ
      exact hFresh f hf hfFree
    exact ihElim (nextHas _ hΓ) (nextVal _ ((ihEx hΓ hv).resolve_left hi) hv)

/-- Enlarging a context preserves the eigenvariable side conditions
when it introduces no new free variable. -/
theorem Derives.weaken_compatible {Ax : Formula → Prop} {Γ Δ : List Formula} {p : Formula}
    (h : Derives Ax Γ p) (hsub : ∀ f ∈ Γ, f ∈ Δ)
    (hfree : ∀ i, (∃ f ∈ Δ, f.Free i) → ∃ f ∈ Γ, f.Free i) :
    Derives Ax Δ p := by
  have step {Γ Δ : List Formula} (q : Formula) (hsub : ∀ f ∈ Γ, f ∈ Δ)
      (hc : ∀ i, (∃ f ∈ Δ, f.Free i) → ∃ f ∈ Γ, f.Free i) :
      (∀ f ∈ q :: Γ, f ∈ q :: Δ) ∧
        (∀ i, (∃ f ∈ q :: Δ, f.Free i) → ∃ f ∈ q :: Γ, f.Free i) := by
    refine ⟨?_,?_⟩
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (hsub _ h)
    · rintro i ⟨f,hf,hi⟩
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ⟨f,List.mem_cons_self,hi⟩
      · obtain ⟨g,hg,hgi⟩ := hc i ⟨f,hf,hi⟩
        exact ⟨g,List.mem_cons_of_mem _ hg,hgi⟩
  induction h generalizing Δ with
  | hyp hf => exact .hyp (hsub _ hf)
  | axiomRule hf => exact .axiomRule hf
  | conjIntro _ _ ih ih' => exact .conjIntro (ih hsub hfree) (ih' hsub hfree)
  | conjLeft _ ih => exact .conjLeft (ih hsub hfree)
  | conjRight _ ih => exact .conjRight (ih hsub hfree)
  | negIntro _ ih => exact .negIntro (ih (step _ hsub hfree).1 (step _ hsub hfree).2)
  | contradiction _ _ ih ih' => exact .contradiction (ih hsub hfree) (ih' hsub hfree)
  | classicalRule _ ih => exact .classicalRule (ih (step _ hsub hfree).1 (step _ hsub hfree).2)
  | reflexivity => exact .reflexivity
  | equality hs _ _ ih ih' => exact .equality hs (ih hsub hfree) (ih' hsub hfree)
  | exIntro hs _ ih => exact .exIntro hs (ih hsub hfree)
  | @exElim Γ i p q hFresh hq _ _ ih ih' =>
    apply Derives.exElim (i := i) (q := q) (p := p)
    · intro f hf hi
      obtain ⟨g,hg,hgi⟩ := hfree i ⟨f,hf,hi⟩
      exact hFresh g hg hgi
    · exact hq
    · exact ih hsub hfree
    · exact ih' (step _ hsub hfree).1 (step _ hsub hfree).2

/-- Enlarging a context by formulas with no free variables is a
special case of support-preserving context weakening. -/
theorem Derives.weaken_closed {Ax : Formula → Prop} {Γ Δ : List Formula} {p : Formula}
    (h : Derives Ax Γ p) (hsub : ∀ f ∈ Γ, f ∈ Δ)
    (hclosed : ∀ f ∈ Δ, f ∉ Γ → ∀ i, ¬ f.Free i) : Derives Ax Δ p := by
  apply h.weaken_compatible hsub
  rintro i ⟨f,hf,hi⟩
  by_cases hm : f ∈ Γ
  · exact ⟨f,hm,hi⟩
  · exact (hclosed f hf hm i hi).elim

/-- A derived formula may be discharged at a closed context even if
its derivation cannot be carried through arbitrary open contexts. -/
theorem Derives.closed_cut {Ax : Formula → Prop} {Γ : List Formula} {p : Formula}
    (h : Derives Ax [] p) (bot : Derives Ax (p :: Γ) Formula.falsum)
    (hΓ : ∀ f ∈ Γ, ∀ i, ¬ f.Free i) :
    Derives Ax Γ Formula.falsum :=
  .contradiction (h.weaken_closed (by simp) fun f hf _ => hΓ f hf) (.negIntro bot)

/-- Identity instances are genuine substitutions, even when the
target variable is shadowed under an existential. -/
theorem Formula.Substitution.same (p : Formula) (i : Nat) : Substitution i i p p := by
  have ident (k : Nat) : (if k = i then i else k) = k := by
    by_cases e : k = i <;> simp [e]
  induction p with
  | equal a b =>
    have h := Substitution.equal (x := i) (y := i) (a := a) (b := b)
    change Substitution i i (.equal a b)
      (.equal (if a = i then i else a) (if b = i then i else b)) at h
    simpa only [ident] using h
  | part a b =>
    have h := Substitution.part (x := i) (y := i) (a := a) (b := b)
    change Substitution i i (.part a b)
      (.part (if a = i then i else a) (if b = i then i else b)) at h
    simpa only [ident] using h
  | labels a b =>
    have h := Substitution.labels (x := i) (y := i) (a := a) (b := b)
    change Substitution i i (.labels a b)
      (.labels (if a = i then i else a) (if b = i then i else b)) at h
    simpa only [ident] using h
  | pair a b c =>
    have h := Substitution.pair (x := i) (y := i) (a := a) (b := b) (c := c)
    change Substitution i i (.pair a b c)
      (.pair (if a = i then i else a) (if b = i then i else b)
        (if c = i then i else c)) at h
    simpa only [ident] using h
  | neg _ ih => exact .neg ih
  | conj _ _ ih₁ ih₂ => exact .conj ih₁ ih₂
  | ex j p ih =>
    by_cases e : j = i
    · subst j
      exact .shadow
    · exact .ex e e ih

/-- Eliminating a universal at its own slot needs no freshness
hypothesis on that slot, even in an open context. -/
theorem Derives.all_identity {Ax : Formula → Prop} {Γ : List Formula} {i : Nat} {p : Formula}
    (h : (.neg (.ex i (.neg p)) : Formula) ∈ Γ) : Derives Ax Γ p := by
  apply Derives.classicalRule
  have hne : Derives Ax (.neg p :: Γ) (.ex i (.neg p)) :=
    .exIntro (Formula.Substitution.same (.neg p) i) (.hyp (by simp))
  exact .contradiction hne (.hyp (List.mem_cons_of_mem _ h))


/-- A series of universal binders, using the original calculus's
negated-existential abbreviation. -/
def Formula.allSlots (xs : List Nat) (p : Formula) : Formula :=
  xs.foldr (fun x q => .neg (.ex x (.neg q))) p

private theorem Derives.neg_allSlots {Ax : Formula → Prop}
    (xs : List Nat) (p : Formula) {Γ : List Formula} (h : .neg p ∈ Γ) :
    Derives Ax Γ (.neg (p.allSlots xs)) := by
  induction xs generalizing Γ with
  | nil => exact .hyp h
  | cons x xs ih =>
    apply Derives.negIntro
    exact .contradiction
      (.exIntro (Formula.Substitution.same (.neg (p.allSlots xs)) x)
        (ih (List.mem_cons_of_mem _ h)))
      (.hyp (by simp [Formula.allSlots]))

/-- Instantiate every universal binder at its own slot. This uses
the closed lemma as a hypothesis throughout the deduction. -/
theorem Derives.allSlots_identity {Ax : Formula → Prop} {Γ : List Formula}
    {xs : List Nat} {p : Formula} (h : p.allSlots xs ∈ Γ) :
    Derives Ax Γ p := by
  apply Derives.classicalRule
  exact .contradiction (.hyp (List.mem_cons_of_mem _ h))
    (Derives.neg_allSlots xs p (by simp))

theorem Derives.allSlots_identity_axiom {Ax : Formula → Prop} {Γ : List Formula}
    {xs : List Nat} {p : Formula} (h : Ax (p.allSlots xs)) :
    Derives Ax Γ p := by
  apply Derives.classicalRule
  exact .contradiction (.axiomRule h) (Derives.neg_allSlots xs p (by simp))

private theorem Derives.axiom_to_context {Ax : Formula → Prop} {a p : Formula}
    {Γ : List Formula} (h : Derives (fun f => Ax f ∨ f = a) Γ p)
    (ha : ∀ i, ¬ a.Free i) : Derives Ax (a :: Γ) p := by
  have exchange {ctx : List Formula} (q : Formula) {p : Formula}
      (h : Derives Ax (a :: q :: ctx) p) : Derives Ax (q :: a :: ctx) p :=
    h.weaken_compatible
      (fun f hf => by simpa only [List.mem_cons, or_left_comm] using hf)
      (fun i ⟨f,hf,hfree⟩ => ⟨f,by simpa only [List.mem_cons, or_left_comm] using hf,hfree⟩)
  induction h with
  | hyp hf => exact .hyp (List.mem_cons_of_mem _ hf)
  | axiomRule h =>
    rcases h with h | rfl
    · exact .axiomRule h
    · exact .hyp (by simp)
  | conjIntro _ _ ih ih' => exact .conjIntro ih ih'
  | conjLeft _ ih => exact .conjLeft ih
  | conjRight _ ih => exact .conjRight ih
  | negIntro _ ih => exact .negIntro (exchange _ ih)
  | contradiction _ _ ih ih' => exact .contradiction ih ih'
  | classicalRule _ ih => exact .classicalRule (exchange _ ih)
  | reflexivity => exact .reflexivity
  | equality hs _ _ ih ih' => exact .equality hs ih ih'
  | exIntro hs _ ih => exact .exIntro hs ih
  | @exElim Γ i p q hFresh hq _ _ ih ih' =>
    exact .exElim (fun f hf => (List.mem_cons.mp hf).elim
      (fun e => e.symm ▸ ha i) (hFresh _)) hq ih (exchange _ ih')

/-- A temporary derived sentence can be used as a nonlogical axiom
through open subderivations of a closed theorem, then removed at the root. -/
theorem Derives.remove_derived_axiom {Ax : Formula → Prop} {a p : Formula}
    (h : Derives (fun f => Ax f ∨ f = a) [] p)
    (hA : Derives Ax [] a) (hClosedA : ∀ i, ¬ a.Free i)
    (hClosedP : ∀ i, ¬ p.Free i) : Derives Ax [] p := by
  have hp : Derives Ax [a] p := h.axiom_to_context hClosedA
  apply Derives.classicalRule
  apply Derives.closed_cut hA _ (by
    intro f hf
    simp at hf
    subst f
    exact hClosedP)
  exact .contradiction
    (hp.weaken_closed (by simp) (fun f hf hn i => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact (hn (by simp)).elim
      · simp only [List.mem_singleton] at hf
        subst f
        exact hClosedP i))
    (.hyp (by simp))

theorem Formula.free_allSlots {xs : List Nat} {p : Formula} {i : Nat} :
    (p.allSlots xs).Free i ↔ p.Free i ∧ i ∉ xs := by
  induction xs with
  | nil => simp [Formula.allSlots]
  | cons x xs ih =>
    change (i ≠ x ∧ (p.allSlots xs).Free i) ↔ p.Free i ∧ i ∉ x :: xs
    simp only [ih, List.mem_cons, not_or]
    exact ⟨fun ⟨hx,hp,hs⟩ => ⟨hp,hx,hs⟩, fun ⟨hp,hx,hs⟩ => ⟨hx,hp,hs⟩⟩

/-- Universal generalization for proofs constructed in every context
whose free slots are contained in the displayed set. The extra slot
allows a contradiction formula fresh for every binder, including zero. -/
theorem Derives.allSlots_of_local {Ax : Formula → Prop} {p : Formula}
    (xs : List Nat) (z : Nat) (hz : z ∉ xs)
    (localProof : ∀ Γ : List Formula,
      (∀ f ∈ Γ, ∀ i, f.Free i → p.Free i ∨ i = z) → Derives Ax Γ p) :
    Derives Ax [] (p.allSlots xs) := by
  have walk {ys : List Nat} (hzy : z ∉ ys) {Γ : List Formula}
      (hFree : ∀ f ∈ Γ, ∀ i, f.Free i → p.Free i ∨ i = z)
      (hFresh : ∀ i ∈ ys, ∀ f ∈ Γ, ¬ f.Free i)
      (hNeg : .neg (p.allSlots ys) ∈ Γ) :
      Derives Ax Γ (.neg (.equal z z)) := by
    induction ys generalizing Γ with
    | nil =>
      apply Derives.negIntro
      have hp := localProof (.equal z z :: Γ) (by
        intro f hf i hi
        rcases List.mem_cons.mp hf with rfl | hf
        · exact Or.inr (hi.elim id id)
        · exact hFree f hf i hi)
      exact .contradiction hp (.hyp (List.mem_cons_of_mem _ hNeg))
    | cons x ys ih =>
      have hxz : z ≠ x := fun e => hzy (List.mem_cons.mpr (Or.inl e))
      have hEx : Derives Ax Γ (.ex x (.neg (p.allSlots ys))) := by
        apply Derives.classicalRule
        exact .contradiction (.hyp (by simp [Formula.allSlots]))
          (.hyp (List.mem_cons_of_mem _ hNeg))
      apply Derives.exElim (hFresh x (by simp))
        (q := .neg (.equal z z)) (by
          intro h
          exact hxz (h.elim Eq.symm Eq.symm)) hEx
      exact ih (fun he => hzy (List.mem_cons_of_mem _ he))
        (by
          intro f hf i hi
          rcases List.mem_cons.mp hf with rfl | hf
          · exact Or.inl ((Formula.free_allSlots.mp hi).1)
          · exact hFree f hf i hi)
        (by
          intro i hi f hf h
          rcases List.mem_cons.mp hf with rfl | hf
          · exact (Formula.free_allSlots.mp h).2 hi
          · exact hFresh i (List.mem_cons_of_mem _ hi) f hf h)
        (by simp)
  apply Derives.classicalRule
  exact .contradiction .reflexivity
    (walk hz (by
      intro f hf i hi
      simp only [List.mem_singleton] at hf
      subst f
      exact Or.inl ((Formula.free_allSlots.mp hi).1))
      (by
        intro i hi f hf h
        simp only [List.mem_singleton] at hf
        subst f
        exact (Formula.free_allSlots.mp h).2 hi)
      (by simp))

/-- Primitive implication abbreviation for syntactic transport. -/
def Formula.implication (p q : Formula) : Formula := .neg (.conj p (.neg q))

theorem Derives.closed_ex_congruence {Ax : Formula → Prop} {p q : Formula} {x z : Nat}
    {xs ys : List Nat} (h : Ax ((p.implication q).allSlots xs))
    (hxz : x ≠ z) (hz : z ∉ ys) :
    Derives Ax [] (((.ex x p : Formula).implication (.ex x q)).allSlots ys) := by
  let r := Formula.conj (.ex x p) (.neg (.ex x q))
  apply Derives.allSlots_of_local ys z hz
  intro Γ hΓ
  apply Derives.negIntro
  have hr : Derives Ax (r :: Γ) r := .hyp (by simp)
  have hfresh (f : Formula) (hf : f ∈ r :: Γ) : ¬ f.Free x := by
    intro hfree
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hfree.elim (fun hi => hi.1 rfl) (fun hi => hi.1 rfl)
    · rcases hΓ f hf x hfree with h | h
      · exact h.elim (fun hi => hi.1 rfl) (fun hi => hi.1 rfl)
      · exact hxz h
  apply Derives.contradiction _ (.conjRight hr)
  apply Derives.exElim hfresh (q := .ex x q) (fun h => h.1 rfl) (.conjLeft hr)
  apply Derives.exIntro (Formula.Substitution.same q x)
  apply Derives.classicalRule
  have hImp : Derives Ax (.neg q :: p :: r :: Γ) (p.implication q) :=
    Derives.allSlots_identity_axiom h
  exact .contradiction (.conjIntro (.hyp (by simp)) (.hyp (by simp))) hImp

private def takeWitness (i : Nat) : Formula := .ex i (.part i i)

theorem no_arbitrary_context_weakening :
    Derives (fun _ => False) [takeWitness 0] (takeWitness 1) ∧
    ¬ Derives (fun _ => False) [.equal 0 0, takeWitness 0] (takeWitness 1) := by
  constructor
  · apply Derives.exElim (i := 0) (p := .part 0 0)
    · intro f hf
      simp at hf
      subst f
      simp [takeWitness, Formula.Free]
    · simp [takeWitness, Formula.Free]
    · exact Derives.hyp (by simp [takeWitness])
    · apply Derives.exIntro (i := 1) (j := 0) (p := .part 1 1) (q := .part 0 0)
      · exact Formula.Substitution.part
      · exact Derives.hyp (by simp)
  · intro h
    apply (show ¬ blockedTruth (takeWitness 1) by simp [takeWitness, blockedTruth])
    apply blocked_sound h
    · simp
    · exact ⟨.equal 0 0, by simp, Or.inl rfl⟩
    · simp [takeWitness, blockedTruth]

/-- Even a proof from closed axioms and an empty context need not
remain a proof after an open hypothesis is added. -/
theorem no_open_weakening_from_closed_axioms :
    let Ax : Formula → Prop := fun f => f = takeWitness 0
    (∀ f, Ax f → ∀ i, ¬ f.Free i) ∧
      Derives Ax [] (takeWitness 1) ∧
      ¬ Derives Ax [.equal 0 0] (takeWitness 1) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · rintro f rfl i hi
    exact hi.1 (hi.2.elim id id)
  · apply Derives.exElim (i := 0) (p := .part 0 0)
    · simp
    · simp [takeWitness, Formula.Free]
    · exact Derives.axiomRule rfl
    · apply Derives.exIntro (i := 1) (j := 0) (p := .part 1 1) (q := .part 0 0)
      · exact Formula.Substitution.part
      · exact Derives.hyp (by simp)
  · intro h
    apply (show ¬ blockedTruth (takeWitness 1) by simp [takeWitness, blockedTruth])
    apply blocked_sound h
    · rintro f rfl
      exact Or.inl rfl
    · exact ⟨.equal 0 0,by simp,Or.inl rfl⟩
    · simp [blockedTruth]


end Mereology.Paired
