import Mereology.SetFormulas
import Mereology.MarkerSyntax

namespace Mereology

universe u
variable {U D : Type u} {M : LanguageStructure D}

/-- A quotient interpretation of a set universe by marker graphs.
Several graphs can represent the same set. -/
structure GraphInterpretation (M : LanguageStructure D) (d : D) (mem : U → U → Prop) where
  value : D → U → Prop
  code_iff : ∀ q, M.IsMarkerCode d q ↔ ∃ x, value q x
  onto : ∀ x, ∃ q, value q x
  equal : ∀ {q r x y}, value q x → value r y → (M.EquivalentCodes d q r ↔ x = y)
  member : ∀ {q r x y}, value q x → value r y → (M.CodeMember d q r ↔ mem x y)

namespace GraphInterpretation

set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open MarkerSyntax

attribute [local irreducible] MarkerSyntax.codeSyntax MarkerSyntax.equalSyntax
  MarkerSyntax.memberSyntax MarkerSyntax.ordinalSyntax

def translate (M : LanguageStructure D) (d : Fin m) (s : Fin n → Fin m) :
    SetFormula n → OpenFormula D m
  | .falsum => .falsum
  | .eq x y => (equalSyntax M).formula.subst
      (.var ∘ extend d (extend (s x) (extend (s y) Fin.elim0)))
  | .mem x y => (memberSyntax M).formula.subst
      (.var ∘ extend d (extend (s x) (extend (s y) Fin.elim0)))
  | .imp a b => .imp (translate M d s a) (translate M d s b)
  | .all p => .all (.imp
      ((codeSyntax M).formula.subst (.var ∘ extend d.succ (extend 0 Fin.elim0)))
      (translate M d.succ (extend 0 (Fin.succ ∘ s)) p))

theorem translate_bare (d : Fin m) (s : Fin n → Fin m) (p : SetFormula n) :
    (translate M d s p).bare = true := by
  induction p generalizing m with
  | falsum => rfl
  | eq x y =>
    exact OpenFormula.bare_rename (p := (equalSyntax M).formula) (equal_bare M) _
  | mem x y =>
    exact OpenFormula.bare_rename (p := (memberSyntax M).formula) (member_bare M) _
  | imp a b ha hb => exact Bool.and_eq_true_iff.mpr ⟨ha d s,hb d s⟩
  | all p hp =>
    have hg : ((codeSyntax M).formula.subst
        (.var ∘ extend d.succ (extend (0 : Fin (m+1)) Fin.elim0))).bare = true :=
      OpenFormula.bare_rename (p := (codeSyntax M).formula) (code_bare M) _
    exact Bool.and_eq_true_iff.mpr ⟨hg,hp _ _⟩

theorem translate_correct {d : D} {mem : U → U → Prop}
    (G : GraphInterpretation M d mem) (p : SetFormula n) (dv : Fin m)
    (s : Fin n → Fin m) (v : Fin m → D) (w : Fin n → U)
    (ed : v dv = d) (hw : ∀ i, G.value (v (s i)) (w i)) :
    (translate M dv s p).eval M v ↔ p.holds mem w := by
  induction p generalizing m with
  | falsum => rfl
  | eq x y =>
    refine (OpenFormula.eval_subst ..).trans (((equalSyntax M).correct _).trans ?_)
    change M.EquivalentCodes (v dv) (v (s x)) (v (s y)) ↔ _
    rw [ed]
    exact G.equal (hw x) (hw y)
  | mem x y =>
    refine (OpenFormula.eval_subst ..).trans (((memberSyntax M).correct _).trans ?_)
    change M.CodeMember (v dv) (v (s x)) (v (s y)) ↔ _
    rw [ed]
    exact G.member (hw x) (hw y)
  | imp a b ha hb =>
    exact imp_congr (ha dv s v w ed hw) (hb dv s v w ed hw)
  | all p hp =>
    let next (q : D) := extend q v
    let lift : Fin (_+1) → Fin (m+1) := extend 0 (Fin.succ ∘ s)
    have gd (q : D) : next q dv.succ = d := ed
    have g (q : D) :
        (((codeSyntax M).formula.subst (.var ∘ extend dv.succ (extend 0 Fin.elim0))).eval M (next q))
          ↔ ∃ x, G.value q x := by
      refine (OpenFormula.eval_subst ..).trans (((codeSyntax M).correct _).trans ?_)
      change M.IsMarkerCode (next q dv.succ) q ↔ _
      rw [gd q]
      exact G.code_iff q
    have ih (q : D) (x : U) (h : G.value q x) :
        (translate M dv.succ lift p).eval M (next q) ↔ p.holds mem (extend x w) :=
      hp dv.succ lift (next q) (extend x w) (gd q)
        (fun i => Fin.cases h (fun j => hw j) i)
    change (∀ q, _ → (translate M dv.succ lift p).eval M (next q)) ↔
      ∀ x, p.holds mem (extend x w)
    constructor
    · intro h x
      obtain ⟨q,hq⟩ := G.onto x
      exact (ih q x hq).mp (h q ((g q).mpr ⟨x,hq⟩))
    · intro h q hq
      obtain ⟨x,hx⟩ := (g q).mp hq
      exact (ih q x hx).mpr (h x)

end GraphInterpretation
end Mereology
