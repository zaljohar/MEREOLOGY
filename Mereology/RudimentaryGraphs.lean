import Mereology.GraphAxioms

namespace Mereology

namespace RudimentaryGraphs

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2

/-- Free variables are the output, the left input and the right input. -/
def pairing : ClassFormula [.set, .set, .set] :=
  .all .set (.iff (.setMem v0 v1) (.disj (.setEq v0 v2) (.setEq v0 v3)))

def difference : ClassFormula [.set, .set, .set] :=
  .all .set (.iff (.setMem v0 v1) (.conj (.setMem v0 v2) (.neg (.setMem v0 v3))))

theorem pairing_total {U Cl : Type u} {N : TwoSortedModel U Cl}
    (T : TwoSortedSetAxioms N) (v : N.Valuation [.set, .set]) :
    ExistsUnique (fun y : U => pairing.holds N (v.push (s := .set) y)) := by
  let a := v .set v0
  let b := v .set v1
  obtain ⟨y, hy⟩ := T.pairing a b
  refine ⟨y, hy, fun z hz => ?_⟩
  exact T.extensionality z y fun x => (hz x).trans (hy x).symm

theorem difference_total {U Cl : Type u} {N : TwoSortedModel U Cl}
    (T : TwoSortedSetAxioms N) (v : N.Valuation [.set, .set]) :
    ExistsUnique (fun y : U => difference.holds N (v.push (s := .set) y)) := by
  let a := v .set v0
  obtain ⟨y, hy⟩ := T.separation (.neg (.setMem v0 v2)) v a
  refine ⟨y, hy, fun z hz => ?_⟩
  exact T.extensionality z y fun x => (hz x).trans (hy x).symm

/-- A total functional set operation has a total graph on codes, with
outputs determined up to graph equivalence. -/
theorem read_operation {D : Type u} {M : LanguageStructure D} (T : Core M)
    {d : D} (hd : M.Empty d) (p : ClassFormula (.set :: Γ))
    (v : Fin Γ.length → D) (hv : Admissible M d Γ v)
    (h : ExistsUnique (fun y : T.Sets hd => p.holds (T.quotientModel hd)
      ((T.readValuation hd v hv).push (s := .set) y))) :
    ∃ q, M.IsGraphCode d q ∧ p.eval M d (extend q v) ∧
      ∀ r, M.IsGraphCode d r → p.eval M d (extend r v) → M.EquivalentCodes d r q := by
  obtain ⟨y, hy, hu⟩ := h
  obtain ⟨q, hq, he⟩ := T.readCode_surj hd .set y
  change T.mkSet hd q hq = y at he
  have hread {r : D} (hr : M.IsGraphCode d r) :
      p.holds (T.quotientModel hd)
        ((T.readValuation hd v hv).push (s := .set) (T.mkSet hd r hr)) ↔
        p.eval M d (extend r v) := by
    exact (T.readValuation_push hd hv (s := .set) hr) ▸
      T.holds_iff_eval hd p (extend r v) (Core.admissible_push hv (s := .set) hr)
  refine ⟨q, hq, (hread hq).mp (he.symm ▸ hy), fun r hr hpr => ?_⟩
  exact (T.mkSet_eq_iff hd hr hq).mp ((hu _ ((hread hr).mpr hpr)).trans he.symm)

theorem pairing_on_codes {D : Type u} {M : LanguageStructure D} (T : Core M)
    {d : D} (hd : M.Empty d) (v : Fin 2 → D) (hv : Admissible M d [.set, .set] v) :
    ∃ q, M.IsGraphCode d q ∧ pairing.eval M d (extend q v) ∧
      ∀ r, M.IsGraphCode d r → pairing.eval M d (extend r v) → M.EquivalentCodes d r q :=
  read_operation T hd pairing v hv (pairing_total (T.quotient_axioms hd) _)

theorem difference_on_codes {D : Type u} {M : LanguageStructure D} (T : Core M)
    {d : D} (hd : M.Empty d) (v : Fin 2 → D) (hv : Admissible M d [.set, .set] v) :
    ∃ q, M.IsGraphCode d q ∧ difference.eval M d (extend q v) ∧
      ∀ r, M.IsGraphCode d r → difference.eval M d (extend r v) → M.EquivalentCodes d r q :=
  read_operation T hd difference v hv (difference_total (T.quotient_axioms hd) _)

end RudimentaryGraphs

end Mereology
