import Mereology.AmbientTreeTuples
import Mereology.PairedTruth

namespace Mereology.AmbientTreeAggregates

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable {T : TwoSortedSetAxioms N} {P : ClassTemplate N [.set]}

open AmbientFiniteTrees (Tree branch branchGraph branchGraph_correct)
open ClassTemplate (val1 val3)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1

private noncomputable def trueRow (i : U) (F : ClassTemplate N [.set]) : ClassTemplate N [.set] :=
  (((F.at1 v0).conj ((AmbientFiniteTrees.treeSpec T P).at1 v0)).conj
    ((branchGraph T).at3 v1 v0 v2)).ex .set |>.fix (s := .set) i

private theorem trueRow_correct (i p : U) (F : ClassTemplate N [.set]) :
    (trueRow (T := T) (P := P) i F).holds (val1 N p) ↔
      ∃ a, Tree T P a ∧ F.holds (val1 N a) ∧ p = branch T i a := by
  simp only [trueRow,ClassTemplate.holds_fix,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    ClassTemplate.holds_at1,ClassTemplate.holds_at3,val1,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact exists_congr fun a =>
    ⟨fun ⟨⟨hf,ha⟩,hp⟩ => ⟨(AmbientFiniteTrees.treeSpec_correct T P a).mp ha,hf,
      (branchGraph_correct T i a p).mp hp⟩,
     fun ⟨ha,hf,hp⟩ => ⟨⟨hf,(AmbientFiniteTrees.treeSpec_correct T P a).mpr ha⟩,
       (branchGraph_correct T i a p).mpr hp⟩⟩

private noncomputable def trueRows : List (U × ClassTemplate N [.set]) → ClassTemplate N [.set]
  | [] => .atom .falsum
  | (i,F) :: xs => (trueRow (T := T) (P := P) i F).disj (trueRows xs)

private theorem trueRows_correct (xs : List (U × ClassTemplate N [.set])) (p : U) :
    (trueRows (T := T) (P := P) xs).holds (val1 N p) ↔
      ∃ i F a, (i,F) ∈ xs ∧ Tree T P a ∧ F.holds (val1 N a) ∧ p = branch T i a := by
  induction xs with
  | nil => simp [trueRows, ClassFormula.holds]
  | cons head xs ih =>
    rcases head with ⟨i,F⟩
    simp only [trueRows, ClassTemplate.holds_disj]
    rw [trueRow_correct, ih]
    constructor
    · rintro (⟨a,ha,hF,hp⟩ | ⟨j,G,a,hm,ha,hG,hp⟩)
      · exact ⟨i,F,a,List.Mem.head _,ha,hF,hp⟩
      · exact ⟨j,G,a,List.Mem.tail _ hm,ha,hG,hp⟩
    · rintro ⟨j,G,a,hm,ha,hG,hp⟩
      rcases List.mem_cons.mp hm with e | hm
      · cases e
        exact Or.inl ⟨a,ha,hG,hp⟩
      · exact Or.inr ⟨j,G,a,hm,ha,hG,hp⟩

/-- Represent the truth rows of a finite program by one aggregate,
allowing an arbitrary represented predicate of assignments at each
line. A leaf marker makes the truth table nonempty. -/
theorem represented_truth_rows (labels : Aggregate T P → Aggregate T P → Prop)
    {z : U} (hz : Tree T P z) (hLeaf : ∃ x, z = AmbientFiniteTrees.leaf T x)
    (xs : List (U × ClassTemplate N [.set])) (hlines : ∀ i F, (i,F) ∈ xs → Tree T P i) :
    ∃ Q : Aggregate T P, covers T P Q z ∧
      ∀ i a (hi : Tree T P i) (ha : Tree T P a),
        (model T P labels).Edge Q (singleton T P hi) (singleton T P ha) ↔
          ∃ F, (i,F) ∈ xs ∧ F.holds (val1 N a) := by
  let zeq : ClassTemplate N [.set] := (ClassTemplate.atom (.setEq v1 v0)).fix (s := .set) z
  let spec := zeq.disj (trueRows (T := T) (P := P) xs)
  have hspec (p : U) : spec.holds (val1 N p) ↔ p = z ∨
      ∃ i F a, (i,F) ∈ xs ∧ Tree T P a ∧ F.holds (val1 N a) ∧ p = branch T i a := by
    simp only [spec,zeq,ClassTemplate.holds_disj,ClassTemplate.holds_fix,
      ClassTemplate.holds_atom,ClassFormula.holds,val1,TwoSortedModel.Valuation.push]
    exact or_congr Iff.rfl (trueRows_correct xs p)
  obtain ⟨Q,hQ⟩ := represent T P spec ⟨z,(hspec z).mpr (Or.inl rfl)⟩ (by
    intro p hp
    rcases (hspec p).mp hp with rfl | ⟨i,F,a,hm,ha,_,rfl⟩
    · exact hz
    · exact AmbientFiniteTrees.tree_branch T (hlines i F hm) ha)
  refine ⟨Q,(hQ z).mpr ((hspec z).mpr (Or.inl rfl)),?_⟩
  intro i a hi ha
  refine (edge_iff labels hi ha).trans ((hQ _).trans ((hspec _).trans ⟨?_,?_⟩))
  · rintro (e | ⟨j,F,b,hm,_,hf,he⟩)
    · obtain ⟨x,hx⟩ := hLeaf
      exact (AmbientFiniteTrees.leaf_ne_branch T x i a (hx.symm.trans e.symm)).elim
    · obtain ⟨rfl,rfl⟩ := AmbientFiniteTrees.branch_injective T he
      exact ⟨F,hm,hf⟩
  · rintro ⟨F,hm,hf⟩
    exact Or.inr ⟨i,F,a,hm,ha,hf,rfl⟩

variable (labels : Aggregate T P → Aggregate T P → Prop)
local notation "K" => model T P labels
variable {w : Aggregate T P} (J : FiniteIndices labels w)

/-- Interpret a finite family of represented row predicates on the
corresponding singleton assignment and line codes. -/
def lineTruth {n : Nat} (row : Fin (n+1) → ClassTemplate N [.set])
    (i s : Aggregate T P) : Prop :=
  ∃ j : Fin (n+1), i = singleton T P (J.valid j.val) ∧
    ∃ a, ∃ ha : Tree T P a, s = singleton T P ha ∧ (row j).holds (val1 N a)

theorem lineTruth_at {n : Nat} (row : Fin (n+1) → ClassTemplate N [.set])
    (i : Fin (n+1)) {a : U} (ha : Tree T P a) :
    lineTruth labels J row (singleton T P (J.valid i.val)) (singleton T P ha) ↔
      (row i).holds (val1 N a) := by
  constructor
  · rintro ⟨j,ej,b,hb,eb,h⟩
    have eq : i = j := by
      apply Fin.ext
      apply J.injective
      exact (singleton_covers T P (J.valid j.val) _).mp
        (ej ▸ (singleton_covers T P (J.valid i.val) _).mpr rfl)
    have er : a = b := (singleton_covers T P hb _).mp
      (eb ▸ (singleton_covers T P ha _).mpr rfl)
    exact eq.symm ▸ er.symm ▸ h
  · intro h
    exact ⟨i,rfl,a,ha,rfl,h⟩

/-- Assemble the formula aggregate and truth aggregate in the same
tree model. The semantic hypotheses are the instruction equations of
the supplied row predicates, before the truth aggregate exists. -/
theorem truth_table_of_lines (C : Paired.BaseTheory K)
    {z : U} (hz : Tree T P z) (hLeaf : ∃ x, z = AmbientFiniteTrees.leaf T x)
    (t I B : Aggregate T P) (hType : (K).IsType (singleton T P hz))
    (tags : Fin 7 → Aggregate T P) (hTags : Function.Injective tags)
    (n m : Nat) (line : Fin (n+1) → U) (valid : ∀ i, Tree T P (line i))
    (ins : Fin (n+1) → Paired.Instruction (Aggregate T P))
    (hCode : ∀ i, (K).InstructionCode (singleton T P hz) w tags
      (singleton T P (J.valid m)) (singleton T P (J.valid i.val))
      (singleton T P (valid i)) (ins i))
    (row : Fin (n+1) → ClassTemplate N [.set])
    (hStep : ∀ i : Fin (n+1), ∀ s R,
      (K).Assignment (singleton T P hz) w I (singleton T P (J.valid m)) s R →
      (lineTruth labels J row (singleton T P (J.valid i.val)) s ↔
        (K).EvalStep t (singleton T P hz) w I B (singleton T P (J.valid m)) R
          (lineTruth labels J row) s (ins i))) :
    ∃ F Q, (K).FormulaCode (singleton T P hz) w tags F (singleton T P (J.valid n))
      (singleton T P (J.valid m)) ∧
      (K).TruthTable t (singleton T P hz) w tags I B F (singleton T P (J.valid n))
        (singleton T P (J.valid m)) Q ∧
      ∀ i s, (K).Edge Q i s ↔ lineTruth labels J row i s := by
  obtain ⟨F,hF,hLines⟩ := formula_code_of_lines labels J hz tags n m line valid ins hCode
  let rows := List.ofFn (fun i : Fin (n+1) => (J.token i.val,row i))
  have hRows (i : U) (R : ClassTemplate N [.set]) : (i,R) ∈ rows ↔
      ∃ j : Fin (n+1), J.token j.val = i ∧ row j = R := by
    rw [List.mem_ofFn]
    exact exists_congr fun _ => Iff.of_eq (Prod.mk.injEq _ _ _ _)
  obtain ⟨Q,hZero,hQ⟩ := represented_truth_rows labels hz hLeaf rows (by
    intro i R hi
    obtain ⟨j,rfl,_⟩ := (hRows i R).mp hi
    exact J.valid j.val)
  have he (i s : Aggregate T P) : (K).Edge Q i s ↔ lineTruth labels J row i s := by
    constructor
    · rintro ⟨p,hp,hpQ⟩
      obtain ⟨a,ha,rfl⟩ := atom_exists_singleton labels (C.pairAtomicity hp).1
      obtain ⟨b,hb,rfl⟩ := atom_exists_singleton labels (C.pairAtomicity hp).2.1
      obtain ⟨R,hR,hr⟩ := (hQ a b ha hb).mp ⟨p,hp,hpQ⟩
      obtain ⟨j,e,hj⟩ := (hRows a R).mp hR
      have eq := ext T P (fun x => (singleton_covers T P ha x).trans
        ((show x = a ↔ x = J.token j.val from by rw [e]).trans
          (singleton_covers T P (J.valid j.val) x).symm))
      exact ⟨j,eq,b,hb,rfl,hj.symm ▸ hr⟩
    · rintro ⟨j,rfl,b,hb,rfl,hr⟩
      exact (hQ (J.token j.val) b (J.valid j.val) hb).mpr
        ⟨row j,(hRows _ _).mpr ⟨j,rfl,rfl⟩,hr⟩
  refine ⟨F,Q,hF,⟨(singleton_atomicPart labels hz).mpr hZero,?_⟩,he⟩
  intro i hi q inst hq hInst s R hAssignment
  have ex : ∃ j : Fin (n+1), i = singleton T P (J.valid j.val) := by
    rcases hi.2 with e | e
    · exact ⟨⟨n,by omega⟩,e⟩
    · obtain ⟨j,hj,rfl⟩ := (J.below n i hi.1).mp e
      exact ⟨⟨j,by omega⟩,rfl⟩
  obtain ⟨j,rfl⟩ := ex
  obtain ⟨a,_,ha⟩ := (hF.2.2 _ hi).1
  have hEq := (ha q hq).trans (ha _ (hLines j)).symm
  subst q
  have hin := C.instructionCode_unique hType hTags hInst (hCode j)
  subst inst
  refine (he _ _).trans ((hStep j s R hAssignment).trans ?_)
  cases ins j <;> simp [Paired.Structure.EvalInstruction,Paired.Structure.EvalStep,he]

end Mereology.AmbientTreeAggregates
