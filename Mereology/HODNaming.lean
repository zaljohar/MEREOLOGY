import Mereology.GraphFormulaTransfer
import Mereology.HODReverseCore

namespace Mereology

universe u
variable {D U Cl : Type u} {M : LanguageStructure D} {N : TwoSortedModel U Cl}

namespace GraphInterpretation

set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- The additional readback facts needed for empty-atom naming. The
label formula is required to be in the original two-relation language. -/
structure Readback (d : D) (I : GraphInterpretation M d N.mem) where
  empty : D → N.Ordinal → Prop
  read : D → U → Prop
  empty_exists : ∀ i, ∃ e, M.Empty e ∧ empty e i
  empty_unique : ∀ {e i j}, empty e i → empty e j → i = j
  ordinal_exists : ∀ e i, empty e i → ∃ q, M.MarkerOrdinalCode d e q ∧ I.value q i.val
  ordinal_sound : ∀ e q, M.MarkerOrdinalCode d e q → ∃ i, empty e i ∧ I.value q i.val
  exists_read : ∀ x, M.Labeled x → ∃ b, read x b
  read_injective : ∀ {x y b}, read x b → read y b → x = y
  labelSyntax : OpenFormula D 3 -- (base marker, labeled object, graph name)
  labelBare : labelSyntax.bare = true
  label_correct : ∀ x q, labelSyntax.eval M (extend d (extend x (extend q Fin.elim0))) ↔
    ∃ b, read x b ∧ I.value q b

open MarkerSyntax

attribute [local irreducible] MarkerSyntax.codeSyntax MarkerSyntax.equalSyntax
  MarkerSyntax.memberSyntax MarkerSyntax.ordinalSyntax

private def guardedName {d : D} (I : GraphInterpretation M d N.mem)
    (R : Readback d I) (G : DefinableOrdinalEnumeration N) : OpenFormula D 3 :=
  let os := (ordinalSyntax M).formula.subst
    (OpenTerm.var ∘ extend (2 : Fin 5) (extend 3 (extend 1 Fin.elim0)))
  let ls := R.labelSyntax.subst
    (OpenTerm.var ∘ extend (2 : Fin 5) (extend 4 (extend 0 Fin.elim0)))
  let es := translate M (2 : Fin 5) (extend 1 (extend 0 Fin.elim0)) G.formula
  .ex (.ex (.conj os (.conj ls es)))

private theorem guardedName_bare {d : D} (I : GraphInterpretation M d N.mem)
    (R : Readback d I) (G : DefinableOrdinalEnumeration N) :
    (guardedName I R G).bare = true :=
  Bool.and_eq_true_iff.mpr
    ⟨OpenFormula.bare_rename (p := (ordinalSyntax M).formula) (ordinal_bare M) _,
      Bool.and_eq_true_iff.mpr ⟨OpenFormula.bare_rename R.labelBare _,
        translate_bare _ _ _⟩⟩

private theorem name_spec {d : D} (I : GraphInterpretation M d N.mem)
    (R : Readback d I) (G : DefinableOrdinalEnumeration N) (x : D) (hx : M.Labeled x) :
    ∃ e, M.Empty e ∧ ∀ y,
      (guardedName I R G).eval M (OpenFormula.namingValuation d e y) ↔ y = x := by
  obtain ⟨b,hb⟩ := R.exists_read x hx
  let i := G.index b
  obtain ⟨e,he,hei⟩ := R.empty_exists i
  refine ⟨e,he,?_⟩
  intro y
  let v (o q : D) := extend q (extend o (OpenFormula.namingValuation d e y))
  have ho (o q : D) :
      ((ordinalSyntax M).formula.subst
        (OpenTerm.var ∘ extend (2 : Fin 5) (extend 3 (extend 1 Fin.elim0)))).eval M (v o q) ↔
        M.MarkerOrdinalCode d e o := by
    refine (OpenFormula.eval_subst ..).trans (((ordinalSyntax M).correct _).trans ?_)
    rfl
  have hl (o q : D) :
      (R.labelSyntax.subst
        (OpenTerm.var ∘ extend (2 : Fin 5) (extend 4 (extend 0 Fin.elim0)))).eval M (v o q) ↔
        ∃ b', R.read y b' ∧ I.value q b' := by
    refine (OpenFormula.eval_subst ..).trans ?_
    have eq : (fun k : Fin 3 =>
        ((OpenTerm.var ∘ extend (2 : Fin 5) (extend 4 (extend 0 Fin.elim0))) k).eval (v o q)) =
        extend d (extend y (extend q Fin.elim0)) := by
      funext k
      exact Fin.cases rfl (fun l => Fin.cases rfl (fun m => Fin.cases rfl (fun t => Fin.elim0 t) m) l) k
    rw [eq]
    exact R.label_correct y q
  have hE (o q : D) (j : N.Ordinal) (b' : U) (hj : I.value o j.val) (hq : I.value q b') :
      (translate M (2 : Fin 5) (extend 1 (extend 0 Fin.elim0)) G.formula).eval M (v o q) ↔
        G.formula.holds N.mem (Interpretation.two j.val b') := by
    apply translate_correct I _ _ _ _ _ rfl
    intro k
    exact Fin.cases hj (fun l => Fin.cases hq (fun t => Fin.elim0 t) l) k
  simp only [guardedName,OpenFormula.eval,v,ho,hl]
  constructor
  · rintro ⟨o,q,hor,⟨b',hb',hq⟩,hh⟩
    obtain ⟨j,hej,ho'⟩ := R.ordinal_sound e o hor
    have e' := R.empty_unique hej hei
    have e'' := (G.holds_value j b').mp ((hE o q j b' ho' hq).mp hh)
    have ev : G.value j = b := e'.symm ▸ G.value_index b
    have eb : b' = b := e''.trans ev
    exact R.read_injective (eb ▸ hb') hb
  · rintro rfl
    obtain ⟨o,hor,ho'⟩ := R.ordinal_exists e i hei
    obtain ⟨q,hq⟩ := I.onto b
    exact ⟨o,q,hor,⟨b,hb,hq⟩,
      (hE o q i b ho' hq).mpr ((G.holds_index i b).mpr rfl)⟩

def LeastEmpty (M : LanguageStructure D) (e : D) : Prop :=
  M.Empty e ∧ ∀ f, M.Empty f → f = e ∨ M.Below e f

private def leastSyntax (M : LanguageStructure D) :
    Defined M 3 (fun v => LeastEmpty M (v 0)) := by open_formula

theorem uniform_naming {d : D} (I : GraphInterpretation M d N.mem)
    (R : Readback d I) (G : DefinableOrdinalEnumeration N)
    (hd : LeastEmpty M d) (unique : ∀ x, LeastEmpty M x → x = d) :
    ∃ p : OpenFormula D 2, p.bare = true ∧ ∀ x, M.Labeled x →
      ∃ e, M.Empty e ∧ ∀ y, p.eval M (extend e (extend y Fin.elim0)) ↔ y = x := by
  let p : OpenFormula D 2 := .ex ((leastSyntax M).formula.conj (guardedName I R G))
  have hb : (leastSyntax M).formula.bare = true := by
    simp only [leastSyntax,OpenFormula.bare,OpenFormula.bareTerm,Bool.and_true]
  have hp : p.bare = true := by
    change ((leastSyntax M).formula.bare && (guardedName I R G).bare) = true
    rw [hb,guardedName_bare I R G]
    rfl
  refine ⟨p,hp,?_⟩
  intro x hx
  obtain ⟨e,he,h⟩ := name_spec I R G x hx
  refine ⟨e,he,?_⟩
  intro y
  change (∃ a, (leastSyntax M).formula.eval M (OpenFormula.namingValuation a e y) ∧
    (guardedName I R G).eval M (OpenFormula.namingValuation a e y)) ↔ y = x
  refine ⟨?_,?_⟩
  · rintro ⟨a,ha,hy⟩
    have ea : a = d := unique a (((leastSyntax M).correct _).mp ha)
    exact (h y).mp (ea ▸ hy)
  · intro hy
    exact ⟨d,((leastSyntax M).correct _).mpr hd,(h y).mpr hy⟩

theorem named_of_readback {d : D} (I : GraphInterpretation M d N.mem)
    (R : Readback d I) (G : DefinableOrdinalEnumeration N)
    (hd : LeastEmpty M d) (unique : ∀ x, LeastEmpty M x → x = d)
    (x : D) (hx : M.Labeled x) : PureEmptyNamed M x := by
  obtain ⟨p,hp,h⟩ := uniform_naming I R G hd unique
  obtain ⟨e,he,hx'⟩ := h x hx
  exact OpenFormula.name_from_one_marker p hp he hx'

end GraphInterpretation
end Mereology
