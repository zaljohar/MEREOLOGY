import Mereology.MarkerGraphDomain

namespace Mereology

universe u v

/-- Parameter-free first-order set formulas with finitely many free
coordinates. The displayed connectives generate all first-order formulas. -/
inductive SetFormula : Nat → Type where
  | falsum : SetFormula n
  | eq : Fin n → Fin n → SetFormula n
  | mem : Fin n → Fin n → SetFormula n
  | imp : SetFormula n → SetFormula n → SetFormula n
  | all : SetFormula (n+1) → SetFormula n

namespace SetFormula

def holds (mem : U → U → Prop) (v : Fin n → U) : SetFormula n → Prop
  | .falsum => False
  | .eq i j => v i = v j
  | .mem i j => mem (v i) (v j)
  | .imp p q => p.holds mem v → q.holds mem v
  | .all p => ∀ x, p.holds mem (extend x v)

variable {U Cl : Type u} {N : TwoSortedModel U Cl}

def ambient (v : Fin n → Variable .set Γ) : SetFormula n → ClassFormula Γ
  | .falsum => .falsum
  | .eq x y => .setEq (v x) (v y)
  | .mem x y => .setMem (v x) (v y)
  | .imp p q => .imp (ambient v p) (ambient v q)
  | .all p => .all .set (ambient (extend .zero (fun i => (v i).succ)) p)

theorem ambient_correct (p : SetFormula n) (v : Fin n → Variable .set Γ)
    (w : N.Valuation Γ) :
    (p.ambient v).holds N w ↔ p.holds N.mem (fun i => w .set (v i)) := by
  induction p generalizing Γ with
  | falsum | eq | mem => rfl
  | imp p q ihp ihq =>
    simp only [ambient,ClassFormula.holds,holds,ihp,ihq]
  | all p ih =>
    simp only [ambient,ClassFormula.holds,holds,ih]
    have e (x : U) : (fun i =>
        w.push (s := .set) x .set (extend .zero (fun i => (v i).succ) i)) =
        extend x (fun i => w .set (v i)) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      simp only [extend_succ,TwoSortedModel.Valuation.push]
    exact forall_congr' fun x => Iff.of_eq (congrArg (fun v => p.holds N.mem v) (e x))

def ambientBinary (N : TwoSortedModel U Cl) (p : SetFormula 2) : ClassTemplate N [.set,.set] :=
  .atom (p.ambient (extend .zero (extend (.succ .zero) Fin.elim0)))

theorem ambientBinary_correct (p : SetFormula 2) (a b : U) :
    (p.ambientBinary N).holds (ClassTemplate.val2 N (s := .set) (t := .set) a b) ↔
      p.holds N.mem (Interpretation.two a b) := by
  refine (ClassTemplate.holds_atom ..).trans ((ambient_correct p _ _).trans ?_)
  apply Iff.of_eq
  congr 1
  funext i
  refine Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i

end SetFormula

variable {U Cl : Type u} {N : TwoSortedModel U Cl}

/-- The particular consequence of V = HOD used by the model argument.
The enumeration graph is supplied by a single parameter-free set formula. -/
structure DefinableOrdinalEnumeration (N : TwoSortedModel U Cl) where
  formula : SetFormula 2
  forward : ∀ i : N.Ordinal, ∃! x, formula.holds N.mem (Interpretation.two i.val x)
  backward : ∀ x : U, ∃! i, formula.holds N.mem (Interpretation.two (i : N.Ordinal).val x)

namespace DefinableOrdinalEnumeration

noncomputable section
variable (G : DefinableOrdinalEnumeration N) (T : TwoSortedSetAxioms N)

def value (i : N.Ordinal) := (G.forward i).choose
def index (p : U) := (G.backward p).choose

theorem holds_value (i : N.Ordinal) (p : U) :
    G.formula.holds N.mem (Interpretation.two i.val p) ↔ p = G.value i :=
  ⟨(G.forward i).choose_spec.2 p,fun h => h.symm ▸ (G.forward i).choose_spec.1⟩

theorem holds_index (i : N.Ordinal) (p : U) :
    G.formula.holds N.mem (Interpretation.two i.val p) ↔ i = G.index p :=
  ⟨(G.backward p).choose_spec.2 i,fun e => e.symm ▸ (G.backward p).choose_spec.1⟩

theorem index_value (i : N.Ordinal) : G.index (G.value i) = i :=
  ((G.holds_index i _).mp ((G.holds_value i _).mpr rfl)).symm

theorem value_index (p : U) : G.value (G.index p) = p :=
  ((G.holds_value _ p).mp ((G.holds_index _ p).mpr rfl)).symm

include T in
private theorem represented :
    ∃ c, ∀ i p, TwoSortedSetAxioms.ClassRelation N c (i : N.Ordinal).val p ↔
      G.formula.holds N.mem (Interpretation.two i.val p) := by
  obtain ⟨c,hc⟩ := ClassTemplate.binary_comprehension T (G.formula.ambientBinary N)
  exact ⟨c,fun i p => (hc i.val p).trans (G.formula.ambientBinary_correct i.val p)⟩

def enumeration : ReverseGlobalChoice.Enumeration (N := N) where
  relation := (G.represented T).choose
  forward i := by
    obtain ⟨x,hx,hu⟩ := G.forward i
    have h := (G.represented T).choose_spec
    exact ⟨x,(h i x).mpr hx,fun y hy => hu y ((h i y).mp hy)⟩
  backward x := by
    obtain ⟨i,hi,hu⟩ := G.backward x
    have h := (G.represented T).choose_spec
    exact ⟨i,(h i x).mpr hi,fun j hj => hu j ((h j x).mp hj)⟩

def coding : RepresentedCoding (N := N) := ReverseGlobalChoice.coding T (G.enumeration T)

def untagged : RepresentedTags T (G.coding T) :=
  let g := ReverseGlobalChoice.tags T (G.enumeration T)
  { g with scheme := { g.scheme with enabled := false } }

end
end DefinableOrdinalEnumeration
end Mereology
