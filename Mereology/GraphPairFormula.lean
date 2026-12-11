import Mereology.GraphFormulaTransfer

namespace Mereology

namespace SetFormula

def not (p : SetFormula n) := p.imp .falsum

def both (p q : SetFormula n) := (p.imp q.not).not

def either (p q : SetFormula n) := p.not.imp q

def iff (p q : SetFormula n) := (p.imp q).both (q.imp p)

theorem holds_iff {U : Type u} (mem : U → U → Prop) (v : Fin n → U) (p q : SetFormula n) :
    (p.iff q).holds mem v ↔ (p.holds mem v ↔ q.holds mem v) := by
  classical
  simp only [iff,both,not,holds]
  exact ⟨fun h => Iff.intro
      (fun hp => Classical.byContradiction fun hn => h (fun k _ => hn (k hp)))
      (fun hq => Classical.byContradiction fun hn => h (fun _ k => hn (k hq))),
    fun h k => k h.mp h.mpr⟩

theorem holds_either {U : Type u} (mem : U → U → Prop) (v : Fin n → U) (p q : SetFormula n) :
    (p.either q).holds mem v ↔ (p.holds mem v ∨ q.holds mem v) := by
  classical
  simp only [either,not,holds]
  constructor
  · intro h
    by_cases hp : p.holds mem v
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro hp hn
    exact hp.elim (fun h => (hn h).elim) id

def orderedPair : SetFormula 3 :=
  SetFormula.all ((SetFormula.mem 0 1).iff
    ((SetFormula.all ((SetFormula.mem 0 1).iff (SetFormula.eq 0 3))).either
      (SetFormula.all ((SetFormula.mem 0 1).iff ((SetFormula.eq 0 3).either (SetFormula.eq 0 4))))))

theorem orderedPair_correct {U Cl : Type u} (N : TwoSortedModel U Cl) (p a b : U) :
    orderedPair.holds N.mem (extend p (extend a (extend b Fin.elim0))) ↔ N.OrderedPair p a b := by
  change (∀ x : U, ((SetFormula.mem 0 1 : SetFormula 4).iff
    ((SetFormula.all ((SetFormula.mem 0 1).iff (SetFormula.eq 0 3))).either
      (SetFormula.all ((SetFormula.mem 0 1).iff ((SetFormula.eq 0 3).either (SetFormula.eq 0 4)))))).holds N.mem
        (extend x (extend p (extend a (extend b Fin.elim0))))) ↔ _
  simp only [holds_iff,holds_either,holds]
  rfl

end SetFormula
end Mereology
