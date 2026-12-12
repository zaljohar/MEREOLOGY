import Mereology.PairedCompleteness.Structural
import Mereology.PairedCompleteness.Henkin
import Mereology.PairedCompleteness.ElementaryAlpha
import Mereology.PairedCompleteness.Regular
namespace Mereology.Paired.Henkin

open Mereology.Paired

private def universalClosure (p : Formula) : Formula :=
  p.allSlots (List.range (bound p))

private theorem universalClosure_closed (p : Formula) (i : Nat) :
    ¬ (universalClosure p).Free i := by
  intro h
  obtain ⟨hp,hn⟩ := Formula.free_allSlots.mp h
  exact hn (List.mem_range.mpr (lt_bound_of_free hp))

private theorem deriveClosure {Ax : Formula → Prop} {p : Formula}
    (h : ∀ Γ : List Formula, Derives Ax Γ p) :
    Derives Ax [] (universalClosure p) :=
  Derives.allSlots_of_local _ (bound p) (by simp) (fun Γ _ => h Γ)

/-- A closed implication packages transport at arbitrary assignments. -/
def ClosedImp (Ax : Formula → Prop) (p q : Formula) : Prop :=
  Derives Ax [] (universalClosure (p.implication q))

private theorem useClosedImp {Ax : Formula → Prop} {p q : Formula}
    {Γ : List Formula} (h : Ax (universalClosure (p.implication q))) :
    Derives Ax Γ (p.implication q) := Derives.allSlots_identity_axiom h

private theorem suppress {Ax : Formula → Prop} {p q r s : Formula}
    (h : ClosedImp Ax p q)
    (step : ClosedImp (fun f => Ax f ∨ f = universalClosure (p.implication q)) r s) :
    ClosedImp Ax r s :=
  Derives.remove_derived_axiom step h
    (universalClosure_closed _) (universalClosure_closed _)

private theorem derivation_mono {Ax By : Formula → Prop} {Γ : List Formula} {p : Formula}
    (h : Derives Ax Γ p) (hAx : ∀ f, Ax f → By f) : Derives By Γ p := by
  induction h with
  | hyp h => exact .hyp h
  | axiomRule h => exact .axiomRule (hAx _ h)
  | conjIntro _ _ ih ih' => exact .conjIntro ih ih'
  | conjLeft _ ih => exact .conjLeft ih
  | conjRight _ ih => exact .conjRight ih
  | negIntro _ ih => exact .negIntro ih
  | contradiction _ _ ih ih' => exact .contradiction ih ih'
  | classicalRule _ ih => exact .classicalRule ih
  | reflexivity => exact .reflexivity
  | equality hS _ _ ih ih' => exact .equality hS ih ih'
  | exIntro hS _ ih => exact .exIntro hS ih
  | exElim hFresh hq _ _ ih ih' => exact .exElim hFresh hq ih ih'

private theorem suppressTwo {Ax : Formula → Prop} {p q r s u v : Formula}
    (h₁ : ClosedImp Ax p q) (h₂ : ClosedImp Ax r s)
    (step : ClosedImp (fun f => (Ax f ∨ f = universalClosure (p.implication q)) ∨
      f = universalClosure (r.implication s)) u v) :
    ClosedImp Ax u v :=
  suppress h₁ (suppress (derivation_mono h₂ (fun _ h => .inl h)) step)

theorem ClosedImp.refl (Ax : Formula → Prop) (p : Formula) : ClosedImp Ax p p := by
  apply deriveClosure
  intro Γ
  apply Derives.negIntro
  have h : Derives Ax (.conj p (.neg p) :: Γ) (.conj p (.neg p)) := .hyp (by simp)
  exact .contradiction (.conjLeft h) (.conjRight h)

theorem ClosedImp.neg {Ax : Formula → Prop} {p q : Formula} (h : ClosedImp Ax p q) :
    ClosedImp Ax (.neg q) (.neg p) := by
  apply suppress h
  apply deriveClosure
  intro Γ
  let r := Formula.conj (.neg q) (.neg (.neg p))
  have hr : Derives (fun f => Ax f ∨ f = universalClosure (p.implication q)) (r :: Γ) r :=
    .hyp (by simp)
  apply Derives.negIntro
  refine .contradiction (.conjIntro ?_ (.conjLeft hr)) (useClosedImp (p := p) (q := q) (.inr rfl))
  apply Derives.classicalRule
  exact .contradiction (.hyp (by simp))
    (.conjRight (.hyp (f := r) (by simp [r])))

theorem ClosedImp.trans {Ax : Formula → Prop} {p q r : Formula}
    (h₁ : ClosedImp Ax p q) (h₂ : ClosedImp Ax q r) : ClosedImp Ax p r := by
  apply suppressTwo h₁ h₂
  apply deriveClosure
  intro Γ
  let f := Formula.conj p (.neg r)
  have hf : Derives (fun g => (Ax g ∨ g = universalClosure (p.implication q)) ∨
      g = universalClosure (q.implication r)) (f :: Γ) f := .hyp (by simp)
  apply Derives.negIntro
  refine .contradiction (.conjIntro ?_ (.conjRight hf))
    (useClosedImp (p := q) (q := r) (.inr rfl))
  apply Derives.classicalRule
  exact .contradiction (.conjIntro (.conjLeft (.hyp (f := f) (by simp [f]))) (.hyp (by simp)))
    (useClosedImp (p := p) (q := q) (.inl (.inr rfl)))

theorem ClosedImp.conj {Ax : Formula → Prop} {p q r s : Formula}
    (h₁ : ClosedImp Ax p q) (h₂ : ClosedImp Ax r s) :
    ClosedImp Ax (.conj p r) (.conj q s) := by
  apply suppressTwo h₁ h₂
  apply deriveClosure
  intro Γ
  let f := Formula.conj (.conj p r) (.neg (.conj q s))
  have hf : Derives (fun g => (Ax g ∨ g = universalClosure (p.implication q)) ∨
      g = universalClosure (r.implication s)) (f :: Γ) f := .hyp (by simp)
  apply Derives.negIntro
  refine .contradiction (.conjIntro ?_ ?_) (.conjRight hf)
  · apply Derives.classicalRule
    exact .contradiction
      (.conjIntro (.conjLeft (.conjLeft (.hyp (f := f) (by simp [f])))) (.hyp (by simp)))
      (useClosedImp (p := p) (q := q) (.inl (.inr rfl)))
  · apply Derives.classicalRule
    exact .contradiction
      (.conjIntro (.conjRight (.conjLeft (.hyp (f := f) (by simp [f])))) (.hyp (by simp)))
      (useClosedImp (p := r) (q := s) (.inr rfl))

theorem ClosedImp.ex {Ax : Formula → Prop} {p q : Formula} (h : ClosedImp Ax p q)
    (x : Nat) : ClosedImp Ax (.ex x p) (.ex x q) := by
  apply suppress h
  unfold ClosedImp universalClosure
  apply Derives.closed_ex_congruence (z := bound ((.ex x p : Formula).implication (.ex x q)) + x + 1)
    (Or.inr rfl)
  · omega
  · simp only [List.mem_range]
    omega

private theorem binds_instantiate (p : Formula) (i x y : Nat) :
    Binds i (instantiate x y p) ↔ Binds i p := by
  induction p with
  | equal | labels | part | pair => exact Iff.rfl
  | neg p ih => exact ih
  | conj p q ihp ihq => exact or_congr ihp ihq
  | ex j p ih =>
    by_cases he : j = x
    · simp [instantiate, he]
    · simp [instantiate, he, Binds, ih]

/-- Process the body first, moving every binder above the fixed floor.
Each chosen name exceeds all names already used in the normalized body. -/
def normalizeAux (floor : Nat) : Formula → Formula
  | .neg p => .neg (normalizeAux floor p)
  | .conj p q => .conj (normalizeAux floor p) (normalizeAux floor q)
  | .ex x p =>
    let q := normalizeAux floor p
    let y := 2 * max floor (bound q) + 1
    .ex y (instantiate x y q)
  | p => p

theorem normalizeAux_binds_lower {f : Formula} {floor i : Nat}
    (h : Binds i (normalizeAux floor f)) : floor ≤ i := by
  induction f with
  | equal | labels | part | pair => exact False.elim h
  | neg _ ih => exact ih h
  | conj _ _ ih₁ ih₂ => exact h.elim ih₁ ih₂
  | ex x p ih =>
    rcases h with h | h
    · rw [h]
      change floor ≤ 2 * max floor (bound (normalizeAux floor p)) + 1
      omega
    · exact ih ((binds_instantiate _ _ _ _).mp h)

theorem normalizeAux_binds_odd {f : Formula} {floor i : Nat}
    (h : Binds i (normalizeAux floor f)) : i % 2 = 1 := by
  induction f with
  | equal | labels | part | pair => exact False.elim h
  | neg _ ih => exact ih h
  | conj _ _ ih₁ ih₂ => exact h.elim ih₁ ih₂
  | ex x p ih =>
    rcases h with h | h
    · rw [h]
      change (2 * max floor (bound (normalizeAux floor p)) + 1) % 2 = 1
      omega
    · exact ih ((binds_instantiate _ _ _ _).mp h)

private theorem free_instantiate (p : Formula) {x y i : Nat} (hy : bound p ≤ y) :
    (instantiate x y p).Free i ↔ p.Free i ∧ i ≠ x ∨ i = y ∧ p.Free x := by
  have index (k : Nat) :
      (i = (if k = x then y else k)) ↔ i = k ∧ i ≠ x ∨ i = y ∧ x = k := by
    by_cases h : k = x
    · subst k
      simp
    · simp [h, Ne.symm h]
      intro h'
      exact h' ▸ h
  induction p with
  | equal a b | labels a b | part a b =>
    change (i = (if a = x then y else a) ∨ i = (if b = x then y else b)) ↔ _
    simp only [index, Formula.Free]
    grind
  | pair a b c =>
    change (i = (if a = x then y else a) ∨ i = (if b = x then y else b) ∨
      i = (if c = x then y else c)) ↔ _
    simp only [index, Formula.Free]
    grind
  | neg p ih =>
    exact ih (Nat.le_trans (Nat.le_succ _) hy)
  | conj p q ih₁ ih₂ =>
    have hm : max (bound p) (bound q) ≤ y := Nat.le_trans (Nat.le_succ _) hy
    simp only [instantiate, Formula.Free, ih₁ (Nat.le_trans (Nat.le_max_left ..) hm),
      ih₂ (Nat.le_trans (Nat.le_max_right ..) hm)]
    grind
  | ex j p ih =>
    by_cases e : j = x
    · subst j
      simp [instantiate, Formula.Free]
      grind
    · have hj : j ≠ y := Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_succ_of_le (Nat.le_max_left ..)) hy)
      have hBound : bound p ≤ y := Nat.le_trans (Nat.le_max_right ..)
          (Nat.le_trans (Nat.le_succ _) hy)
      simp only [instantiate, if_neg e, Formula.Free, ih hBound]
      grind

theorem normalizeAux_free_iff (f : Formula) (floor i : Nat) (hFloor : bound f ≤ floor) :
    (normalizeAux floor f).Free i ↔ f.Free i := by
  induction f with
  | equal | labels | part | pair => exact Iff.rfl
  | neg p ih => exact ih (Nat.le_trans (Nat.le_succ _) hFloor)
  | conj p q ih₁ ih₂ =>
    have hm : max (bound p) (bound q) ≤ floor := Nat.le_trans (Nat.le_succ _) hFloor
    exact or_congr (ih₁ (Nat.le_trans (Nat.le_max_left ..) hm))
      (ih₂ (Nat.le_trans (Nat.le_max_right ..) hm))
  | ex x p ih =>
    let q := normalizeAux floor p
    let y := 2 * max floor (bound q) + 1
    have hy : bound q ≤ y := by dsimp [y]; omega
    have hBy : bound p ≤ floor := Nat.le_trans (Nat.le_max_right ..)
      (Nat.le_trans (Nat.le_succ _) hFloor)
    have hpy : ¬ p.Free y := by
      intro hp
      have hl := lt_bound_of_free hp
      dsimp [y] at hl
      omega
    change i ≠ y ∧ (instantiate x y q).Free i ↔ i ≠ x ∧ p.Free i
    rw [free_instantiate q hy]
    change i ≠ y ∧ ((normalizeAux floor p).Free i ∧ i ≠ x ∨ i = y ∧ q.Free x) ↔ _
    rw [ih hBy]
    grind

private theorem lt_bound_of_binds {p : Formula} {i : Nat} (h : Binds i p) : i < bound p := by
  induction p with
  | equal | labels | part | pair => exact False.elim h
  | neg p ih => exact Nat.lt.step (ih h)
  | conj p q ih₁ ih₂ =>
    exact h.elim
      (fun h₁ => Nat.lt.step (Nat.lt_of_lt_of_le (ih₁ h₁) (Nat.le_max_left ..)))
      (fun h₂ => Nat.lt.step (Nat.lt_of_lt_of_le (ih₂ h₂) (Nat.le_max_right ..)))
  | ex x p ih =>
    rcases h with rfl | h
    · exact Nat.lt_succ_of_le (Nat.le_max_left ..)
    · exact Nat.lt.step (Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..))

private def NoShadow : Formula → Prop
  | .equal .. | .labels .. | .part .. | .pair .. => True
  | .neg p => NoShadow p
  | .conj p q => NoShadow p ∧ NoShadow q
  | .ex x p => (¬ Binds x p) ∧ NoShadow p

private theorem noShadow_instantiate (p : Formula) (x y : Nat) :
    NoShadow p → NoShadow (instantiate x y p) := by
  induction p with
  | equal | labels | part | pair => exact id
  | neg p ih => exact ih
  | conj p q hp hq =>
    exact fun h => ⟨hp h.1,hq h.2⟩
  | ex j p ih =>
    by_cases e : j = x
    · simpa only [instantiate, if_pos e] using id
    · intro ⟨hf,h⟩
      simp only [instantiate, if_neg e, NoShadow]
      exact ⟨fun g => hf ((binds_instantiate _ _ _ _).mp g),ih h⟩

private theorem normalizeAux_noShadow (floor : Nat) (f : Formula) :
    NoShadow (normalizeAux floor f) := by
  induction f with
  | equal | labels | part | pair => exact trivial
  | neg p ih => exact ih
  | conj p q ih₁ ih₂ => exact ⟨ih₁,ih₂⟩
  | ex x p ih =>
    let q := normalizeAux floor p
    let y := 2 * max floor (bound q) + 1
    have hy : bound q ≤ y := by dsimp [y]; omega
    refine ⟨fun h => Nat.not_lt_of_ge hy (lt_bound_of_binds
      ((binds_instantiate q y x y).mp h)),noShadow_instantiate q x y ih⟩

private theorem scoped_of_noShadow (f : Formula) {param active : Nat → Prop}
    (h : NoShadow f)
    (hp : ∀ i, Binds i f → ¬ param i)
    (ha : ∀ i, Binds i f → ¬ active i)
    (hf : ∀ i, f.Free i → param i ∨ active i) :
    Scoped param active f := by
  induction f generalizing active with
  | equal i j | labels i j | part i j => exact ⟨hf i (Or.inl rfl),hf j (Or.inr rfl)⟩
  | pair i j k => exact ⟨hf i (Or.inl rfl),hf j (Or.inr (Or.inl rfl)),hf k (Or.inr (Or.inr rfl))⟩
  | neg p ih => exact ih h hp ha hf
  | conj p q ih₁ ih₂ =>
    exact ⟨ih₁ h.1 (fun i hi => hp i (Or.inl hi)) (fun i hi => ha i (Or.inl hi))
      (fun i hi => hf i (Or.inl hi)),
      ih₂ h.2 (fun i hi => hp i (Or.inr hi)) (fun i hi => ha i (Or.inr hi))
        (fun i hi => hf i (Or.inr hi))⟩
  | ex x p ih =>
    refine ⟨hp x (Or.inl rfl),ha x (Or.inl rfl),
      ih h.2 (fun i hi => hp i (Or.inr hi)) ?_ ?_⟩
    · intro i hi hf'
      rcases hf' with rfl | hf'
      · exact h.1 hi
      · exact ha i (Or.inr hi) hf'
    · intro i hi
      by_cases e : i = x
      · exact Or.inr (Or.inl e)
      · exact (hf i ⟨e,hi⟩).imp id Or.inr

theorem normalizeAux_regular (f : Formula) (floor : Nat) (hFloor : bound f ≤ floor)
    (hf : ∀ i, f.Free i → i % 2 = 0) :
    Regular (fun i => i % 2 = 0) (normalizeAux floor f) :=
  scoped_of_noShadow _ (normalizeAux_noShadow _ _)
    (fun i hi hp => by have hb := normalizeAux_binds_odd hi; omega)
    (fun _ _ h => h) (fun i hi => Or.inl
      (hf i ((normalizeAux_free_iff f floor i hFloor).mp hi)))

theorem normalizeAux_transport (Ax : Formula → Prop) (f : Formula) (floor : Nat)
    (hFloor : bound f ≤ floor) :
    ClosedImp Ax f (normalizeAux floor f) ∧ ClosedImp Ax (normalizeAux floor f) f := by
  induction f with
  | equal | labels | part | pair =>
    exact ⟨ClosedImp.refl _ _, ClosedImp.refl _ _⟩
  | neg p ih =>
    obtain ⟨hp,hq⟩ := ih (Nat.le_trans (Nat.le_succ _) hFloor)
    exact ⟨hq.neg,hp.neg⟩
  | conj p q ih₁ ih₂ =>
    have hm : max (bound p) (bound q) ≤ floor := Nat.le_trans (Nat.le_succ _) hFloor
    obtain ⟨hp,hq⟩ := ih₁ (Nat.le_trans (Nat.le_max_left ..) hm)
    obtain ⟨hr,hs⟩ := ih₂ (Nat.le_trans (Nat.le_max_right ..) hm)
    exact ⟨hp.conj hr,hq.conj hs⟩
  | ex x p ih =>
    let q := normalizeAux floor p
    let y := 2 * max floor (bound q) + 1
    have hx : x < floor :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left ..)) hFloor
    have hxy : x ≠ y := by
      dsimp [y]
      omega
    have hy : bound q ≤ y := by
      dsimp [y]
      omega
    have hb : ¬ Binds x q := fun h => Nat.not_le_of_lt hx (normalizeAux_binds_lower h)
    obtain ⟨hp,hq⟩ := ih (Nat.le_trans (Nat.le_max_right ..)
      (Nat.le_trans (Nat.le_succ _) hFloor))
    have hF : ClosedImp Ax (.ex x q) (.ex y (instantiate x y q)) := by
      unfold ClosedImp universalClosure
      apply closed_alpha_forward (z := bound ((.ex x q : Formula).implication
        (.ex y (instantiate x y q))) + x + 1) hxy hy hb
      · omega
      · simp only [List.mem_range]; omega
    have hB : ClosedImp Ax (.ex y (instantiate x y q)) (.ex x q) := by
      unfold ClosedImp universalClosure
      apply closed_alpha_backward (z := bound ((.ex y (instantiate x y q) : Formula).implication
        (.ex x q)) + y + 1) hy
      · omega
      · simp only [List.mem_range]; omega
    exact ⟨(hp.ex x).trans hF,hB.trans (hq.ex x)⟩

def normalizeBinders (p : Formula) : Formula := normalizeAux (bound p) p

theorem normalizeBinders_regular (p : Formula) (hp : ∀ i, ¬ p.Free i) :
    Regular (fun i => i % 2 = 0) (normalizeBinders p) :=
  normalizeAux_regular p _ (Nat.le_refl _) (fun i hi => (hp i hi).elim)

theorem normalizeBinders_free_iff (p : Formula) (i : Nat) :
    (normalizeBinders p).Free i ↔ p.Free i :=
  normalizeAux_free_iff p _ i (Nat.le_refl _)

theorem normalizeBinders_transport (Ax : Formula → Prop) (p : Formula) :
    ClosedImp Ax p (normalizeBinders p) ∧ ClosedImp Ax (normalizeBinders p) p :=
  normalizeAux_transport Ax p _ (Nat.le_refl _)

private theorem realize_allSlots_identity {D : Type u} {M : Structure D}
    (v : Nat → D) (p : Formula) (xs : List Nat)
    (h : (p.allSlots xs).realize M v) : p.realize M v := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    apply Classical.byContradiction
    intro hn
    have he : assign v x (v x) = v := by
      funext i
      by_cases e : i = x <;> simp [assign,e]
    exact h ⟨v x, he.symm ▸ hn⟩

theorem normalizeBinders_realize_iff {D : Type u} (M : Structure D) (v : Nat → D)
    (p : Formula) : (normalizeBinders p).realize M v ↔ p.realize M v := by
  have applyClosed {p q : Formula} (h : ClosedImp (fun _ => False) p q)
      (hp : p.realize M v) : q.realize M v := by
    have hTruth := h.sound M (fun _ h => h.elim) v (by simp)
    apply Classical.byContradiction
    intro hn
    exact realize_allSlots_identity v _ _ hTruth ⟨hp,hn⟩
  have ⟨hF,hB⟩ := normalizeBinders_transport (fun _ => False) p
  exact ⟨applyClosed hB,applyClosed hF⟩

theorem normalizeBinders_derives_from_axiom {Ax : Formula → Prop} {p : Formula}
    (h : Ax p) (hc : ∀ i, ¬ p.Free i) : Derives Ax [] (normalizeBinders p) := by
  let q := normalizeBinders p
  have hClosed : ∀ i, ¬ q.Free i := fun i hi => hc i ((normalizeBinders_free_iff p i).mp hi)
  have hF := (normalizeBinders_transport Ax p).1
  apply Derives.remove_derived_axiom (a := universalClosure (p.implication q)) _ hF
    (universalClosure_closed _) hClosed
  apply Derives.classicalRule
  exact .contradiction (.conjIntro (.axiomRule (.inl h)) (.hyp (by simp)))
    (useClosedImp (p := p) (q := q) (.inr rfl))


end Mereology.Paired.Henkin
