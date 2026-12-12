import Mereology.Names
import Mereology.OpenQuotation

namespace Mereology

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace OpenFormula

def bareTerm : OpenTerm D n → Bool
  | .var _ => true
  | .param _ => false

/-- A formula with only variable terms, before supplying its valuation. -/
def bare : OpenFormula D n → Bool
  | .falsum => true
  | .equal a b | .part a b | .labels a b => bareTerm a && bareTerm b
  | .conj p q | .disj p q | .imp p q | .iff p q => p.bare && q.bare
  | .neg p => p.bare
  | .all p | .ex p => p.bare

theorem bareTerms_extend (t : OpenTerm D m) (s : Fin n → OpenTerm D m) :
    (∀ i, bareTerm (extend t s i) = true) ↔
      bareTerm t = true ∧ ∀ i, bareTerm (s i) = true :=
  ⟨fun h => ⟨h 0,fun i => h i.succ⟩,fun ⟨h₀,h⟩ i =>
    Fin.cases h₀ (fun _ => h _) i⟩

theorem bareTerms_empty : ∀ i, bareTerm (Fin.elim0 i : OpenTerm D m) = true :=
  fun i => Fin.elim0 i

theorem bareTerm_var (i : Fin m) : bareTerm (OpenTerm.var (D := D) i) = true := rfl

private theorem lift_bare {s : Fin n → OpenTerm D m} (h : ∀ i, bareTerm (s i) = true)
    (j : Fin (n+1)) : bareTerm (OpenTerm.lift s j) = true := by
  refine Fin.cases rfl (fun i => ?_) j
  simp only [OpenTerm.lift,Fin.cases_succ]
  cases e : s i with
  | var _ => rfl
  | param _ => simpa only [e,bareTerm] using h i

theorem bare_subst {p : OpenFormula D n} (hp : p.bare = true)
    (s : Fin n → OpenTerm D m) (hs : ∀ i, bareTerm (s i) = true) :
    (p.subst s).bare = true := by
  induction p generalizing m with
  | falsum => rfl
  | equal a b | part a b | labels a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hp
    have ht (t : OpenTerm D _) (h : bareTerm t = true) : bareTerm (t.subst s) = true := by
      cases t with
      | var i => exact hs i
      | param _ => contradiction
    exact Bool.and_eq_true_iff.mpr ⟨ht a ha,ht b hb⟩
  | conj a b ia ib | disj a b ia ib | imp a b ia ib | iff a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hp
    exact Bool.and_eq_true_iff.mpr ⟨ia ha s hs,ib hb s hs⟩
  | neg p ih => exact ih hp s hs
  | all p ih | ex p ih => exact ih hp _ (lift_bare hs)

theorem bare_rename {p : OpenFormula D n} (hp : p.bare = true) (s : Fin n → Fin m) :
    (p.subst (OpenTerm.var ∘ s)).bare = true :=
  bare_subst hp _ fun _ => rfl

private def nth (i : Fin n) : Nat := n - 1 - i.val

private def eraseTerm : OpenTerm D n → Nat
  | .var i => nth i
  | .param _ => 0

private def erase : OpenFormula D n → Formula
  | .falsum => .falsum
  | .equal a b => .equal (eraseTerm a) (eraseTerm b)
  | .part a b => .part (eraseTerm a) (eraseTerm b)
  | .labels a b => .labels (eraseTerm a) (eraseTerm b)
  | .conj p q => .conj p.erase q.erase
  | .disj p q => .disj p.erase q.erase
  | .imp p q => .imp p.erase q.erase
  | .iff p q => .iff p.erase q.erase
  | .neg p => .neg p.erase
  | .all p => .all n p.erase
  | .ex p => .ex n p.erase

private theorem eraseTerm_correct (a : OpenTerm D n) (ha : bareTerm a = true)
    (v : Fin n → D) (w : Nat → D) (hw : ∀ i, w (nth i) = v i) :
    w (eraseTerm a) = a.eval v := by
  cases a with
  | var i => exact hw i
  | param a => contradiction

private theorem erase_correct (p : OpenFormula D n) (hp : p.bare = true)
    (v : Fin n → D) (w : Nat → D) (hw : ∀ i, w (nth i) = v i) :
    p.erase.realize M w ↔ p.eval M v := by
  induction p generalizing w with
  | falsum => rfl
  | equal a b | part a b | labels a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hp
    simp only [erase, Formula.realize, eval, eraseTerm_correct a ha v w hw,
      eraseTerm_correct b hb v w hw]
  | conj p q h₁ h₂ | disj p q h₁ h₂ | imp p q h₁ h₂ | iff p q h₁ h₂ =>
    obtain ⟨hp,hq⟩ := Bool.and_eq_true_iff.mp hp
    simp only [erase, Formula.realize, eval, h₁ hp v w hw, h₂ hq v w hw]
  | neg p ih =>
    simp only [erase, Formula.realize, eval, ih hp v w hw]
  | @all k p ih | @ex k p ih =>
    have h (x : D) : p.erase.realize M (assign w k x) ↔ p.eval M (extend x v) := by
      apply ih hp
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [nth]
      · have he : nth j.succ = nth j := by simp [nth]; omega
        have hn : nth j ≠ k := by have hj := j.isLt; unfold nth; omega
        rw [he, assign_other _ _ _ _ hn, hw, extend_succ]
    simp only [erase, Formula.realize, eval, h]

/-- Erase a bare open formula to numbered object-language syntax.
In a context of length `n`, the last slot becomes variable zero. -/
theorem bare_numbered {p : OpenFormula D n} (hp : p.bare = true) :
    ∃ f : Formula, ∀ (v : Fin n → D) (w : Nat → D),
      (∀ i, w (n - 1 - i.val) = v i) → (f.realize M w ↔ p.eval M v) :=
  ⟨p.erase,fun v w h => erase_correct p hp v w h⟩

def namingValuation (tag root y : D) : Fin 3 → D :=
  extend tag (extend root (extend y Fin.elim0))

/-- A checkable bridge from a parameter-free ternary formula to a name
with two empty-marker parameters. -/
theorem name_from_two_markers (p : OpenFormula D 3) (hp : p.bare = true)
    {tag root x : D} (ht : M.Empty tag) (hr : M.Empty root)
    (h : ∀ y, p.eval M (namingValuation tag root y) ↔ y = x) :
    PureEmptyNamed M x := by
  let w (i : Nat) := if i = 1 then root else tag
  refine ⟨p.erase,w,?_,?_⟩
  · intro i _ _
    by_cases hi : i = 1 <;> simp [w, hi, ht, hr]
  · intro y
    refine (erase_correct p hp (namingValuation tag root y) (assign w 0 y) ?_).trans (h y)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · refine Fin.cases ?_ (fun n => Fin.elim0 n) k
        rfl

theorem name_from_one_marker (p : OpenFormula D 2) (hp : p.bare = true)
    {e x : D} (he : M.Empty e)
    (h : ∀ y, p.eval M (extend e (extend y Fin.elim0)) ↔ y = x) :
    PureEmptyNamed M x := by
  let w (_ : Nat) := e
  refine ⟨p.erase,w,fun _ _ _ => he,?_⟩
  intro y
  refine (erase_correct p hp (extend e (extend y Fin.elim0)) (assign w 0 y) ?_).trans (h y)
  intro i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i

end OpenFormula

namespace LanguageStructure

/-- A profile is mixed if two of its members have different grades. -/
def Mixed (M : LanguageStructure D) (c : D) : Prop :=
  ∃ a b e f, M.Member a c ∧ M.Member b c ∧ M.HasType a e ∧ M.HasType b f ∧ e ≠ f

def NamedAtTag (M : LanguageStructure D) (tag root y : D) : Prop :=
  ∃ c a, M.HasType c tag ∧ M.Mixed c ∧ M.HasType a root ∧ y ≠ a ∧ M.Member y c

end LanguageStructure

private def taggedFormula (M : LanguageStructure D) :
    Defined M 3 (fun v => M.NamedAtTag (v 0) (v 1) (v 2)) := by
  open_formula

/-- The reverse construction's private mixed profile gives an
original-language name with empty-atom parameters. -/
theorem pure_name_of_private_tag {tag root x c a : D} (ht : M.Empty tag) (hr : M.Empty root)
    (hc : M.HasType c tag) (hm : M.Mixed c)
    (hcu : ∀ u, M.HasType u tag → M.Mixed u → u = c)
    (ha : M.HasType a root) (hau : ∀ u, M.HasType u root → u = a)
    (hxa : x ≠ a) (hx : M.Member x c) (hmem : ∀ y, M.Member y c → y = a ∨ y = x) :
    PureEmptyNamed M x := by
  apply OpenFormula.name_from_two_markers (taggedFormula M).formula (by rfl) ht hr
  intro y
  refine ((taggedFormula M).correct _).trans ?_
  change M.NamedAtTag tag root y ↔ y = x
  constructor
  · rintro ⟨c',a',hc',hm',ha',hne,hy⟩
    have ec := hcu c' hc' hm'
    have ea := hau a' ha'
    exact (hmem y (ec ▸ hy)).resolve_left (ea ▸ hne)
  · rintro rfl
    exact ⟨c,a,hc,hm,ha,hxa,hx⟩

private def emptyProfileFormula (M : LanguageStructure D) :
    Defined M 3 (fun v => M.HasType (v 2) (v 0) ∧ ¬ ∃ a, M.Member a (v 2)) :=
  by open_formula

private def inhabitedProfileFormula (M : LanguageStructure D) :
    Defined M 3 (fun v => M.HasType (v 2) (v 0) ∧ ∃ a, M.Member a (v 2)) :=
  by open_formula

theorem pure_name_of_unique_empty_payload {e x : D} (he : M.Empty e)
    (hx : M.HasType x e) (hn : ¬ ∃ a, M.Member a x)
    (hu : ∀ y, M.HasType y e → (¬ ∃ a, M.Member a y) → y = x) :
    PureEmptyNamed M x := by
  apply OpenFormula.name_from_two_markers (emptyProfileFormula M).formula (by rfl) he he
  intro y
  refine ((emptyProfileFormula M).correct _).trans ?_
  exact ⟨fun h => hu y h.1 h.2, fun h => h.symm ▸ ⟨hx,hn⟩⟩

theorem pure_name_of_unique_nonempty_payload {e x : D} (he : M.Empty e)
    (hx : M.HasType x e) (hn : ∃ a, M.Member a x)
    (hu : ∀ y, M.HasType y e → (∃ a, M.Member a y) → y = x) :
    PureEmptyNamed M x := by
  apply OpenFormula.name_from_two_markers (inhabitedProfileFormula M).formula (by rfl) he he
  intro y
  refine ((inhabitedProfileFormula M).correct _).trans ?_
  exact ⟨fun h => hu y h.1 h.2, fun h => h.symm ▸ ⟨hx,hn⟩⟩

end Mereology
