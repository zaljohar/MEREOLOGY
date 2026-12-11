import Mereology.AmbientTreeTuples

namespace Mereology.AmbientTreeAggregates

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N)

open AmbientFiniteTrees (branch branchGraph branchGraph_correct)
open ClassTemplate (val1 val2)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2

private def same (a b : Variable .set Γ) : ClassTemplate N Γ := .atom (.setEq a b)
@[simp] private theorem holds_same (a b : Variable .set Γ) (v : N.Valuation Γ) :
    (same a b).holds v ↔ v .set a = v .set b := ClassTemplate.holds_atom ..

/-- A first-order ambient test for a tuple of a fixed standard length,
with all entries satisfying a represented code predicate. -/
noncomputable def tupleSpec (z : U) (allowed : ClassTemplate N [.set]) :
    Nat → ClassTemplate N [.set]
  | 0 => (same v1 v0).fix (s := .set) z
  | n+1 =>
    let body : ClassTemplate N [.set,.set,.set] :=
      (((branchGraph T).at3 v1 v0 v2).conj (allowed.at1 v1)).conj
        ((tupleSpec z allowed n).at1 v0)
    (body.ex .set).ex .set

theorem tupleSpec_correct (z : U) (allowed : ClassTemplate N [.set]) (n : Nat) (s : U) :
    (tupleSpec T z allowed n).holds (val1 N s) ↔
      ∃ xs : List U, xs.length = n ∧
        (∀ a ∈ xs, allowed.holds (val1 N a)) ∧ s = tuple (T := T) z xs := by
  induction n generalizing s with
  | zero =>
    simp only [tupleSpec,ClassTemplate.holds_fix,holds_same,val1,TwoSortedModel.Valuation.push]
    exact ⟨fun e => ⟨[],rfl,fun _ h => (List.not_mem_nil h).elim,e⟩,fun ⟨xs,h,_,e⟩ => by
      obtain rfl := List.length_eq_zero_iff.mp h
      exact e⟩
  | succ n ih =>
    simp only [tupleSpec,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_at1,
      ClassTemplate.holds_at3,val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨a,b,⟨hPair,ha⟩,hb⟩
      obtain ⟨xs,hLen,hAllowed,rfl⟩ := (ih b).mp hb
      refine ⟨a::xs,congrArg Nat.succ hLen,?_,(branchGraph_correct T _ _ s).mp hPair⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ha
      · exact hAllowed y hy
    · rintro ⟨xs,hLen,hAllowed,rfl⟩
      cases xs with
      | nil => simp at hLen
      | cons a as =>
        refine ⟨a,tuple (T := T) z as,
          ⟨(branchGraph_correct T _ _ _).mpr rfl,hAllowed a (List.Mem.head _)⟩,?_⟩
        exact (ih _).mpr ⟨as,Nat.succ.inj hLen,fun y hy => hAllowed y (List.Mem.tail _ hy),rfl⟩

/-- The end marker lies in the leaf summand, so it cannot be mistaken
for a branch. The raw tuple code is therefore injective. -/
theorem tuple_injective {z : U} (hz : ∃ x, z = AmbientFiniteTrees.leaf T x) :
    Function.Injective (tuple (T := T) z) := by
  obtain ⟨a,rfl⟩ := hz
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons b bs => exact (AmbientFiniteTrees.leaf_ne_branch T _ _ _ h).elim
  | cons a as ih =>
    intro ys h
    cases ys with
    | nil => exact (AmbientFiniteTrees.leaf_ne_branch T _ _ _ h.symm).elim
    | cons b bs =>
      have ⟨e₁,e₂⟩ := AmbientFiniteTrees.branch_injective T h
      exact e₁ ▸ congrArg (List.cons a) (ih e₂)

/-- Read a standard position of an ambient tuple code. -/
noncomputable def positionSpec : Nat → ClassTemplate N [.set,.set]
  | 0 => ((branchGraph T).at3 v2 v0 v1).ex .set
  | n+1 =>
    let body : ClassTemplate N [.set,.set,.set,.set] :=
      ((branchGraph T).at3 v1 v0 v2).conj ((positionSpec n).at2 v0 v3)
    (body.ex .set).ex .set

theorem positionSpec_correct (z : U) (xs : List U) (i : Nat) (hi : i < xs.length) (a : U) :
    (positionSpec T i).holds (val2 N (tuple (T := T) z xs) a) ↔ a = xs[i] := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at hi
    | cons b bs =>
      simp only [positionSpec,ClassTemplate.holds_ex,ClassTemplate.holds_at3,
        val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain,tuple,List.getElem_cons_zero]
      exact ⟨fun ⟨tail,h⟩ => (AmbientFiniteTrees.branch_injective T
        ((branchGraph_correct T a tail _).mp h)).1.symm,
        fun e => ⟨tuple (T := T) z bs,(branchGraph_correct T a _ _).mpr (by rw [e])⟩⟩
  | succ i ih =>
    cases xs with
    | nil => simp at hi
    | cons b bs =>
      have hLen : i < bs.length := by simpa using hi
      simp only [positionSpec,ClassTemplate.holds_ex,ClassTemplate.holds_at3,ClassTemplate.holds_at2,
        ClassTemplate.holds_conj,val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain,tuple,
        List.getElem_cons_succ]
      constructor
      · rintro ⟨x,y,hxy,ha⟩
        obtain ⟨_,he⟩ := AmbientFiniteTrees.branch_injective T
          ((branchGraph_correct T x y _).mp hxy)
        subst y
        exact (ih bs hLen).mp ha
      · intro e
        exact ⟨b,tuple (T := T) z bs,(branchGraph_correct T b _ _).mpr rfl,(ih bs hLen).mpr e⟩

private noncomputable def positionEqual (i : Nat) : ClassTemplate N [.set,.set] :=
  (((positionSpec T i).at2 v1 v0).conj ((positionSpec T i).at2 v2 v0)).ex .set

private theorem positionEqual_correct (z : U) (xs ys : List U) (i : Nat)
    (hx : i < xs.length) (hy : i < ys.length) :
    (positionEqual T i).holds (val2 N (tuple (T := T) z xs) (tuple (T := T) z ys)) ↔
      xs[i] = ys[i] := by
  simp only [positionEqual,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    ClassTemplate.holds_at2,val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact ⟨fun ⟨a,h₁,h₂⟩ => ((positionSpec_correct T z xs i hx a).mp h₁).symm.trans
    ((positionSpec_correct T z ys i hy a).mp h₂),
    fun e => ⟨xs[i],(positionSpec_correct T z xs i hx _).mpr rfl,
      (positionSpec_correct T z ys i hy _).mpr e⟩⟩

/-- Agreement at a fixed finite family of positions, omitting one slot. -/
noncomputable def agreeSpec (skip : Nat) : Nat → ClassTemplate N [.set,.set]
  | 0 => (ClassTemplate.atom .falsum).neg
  | n+1 => if n = skip then agreeSpec skip n else (agreeSpec skip n).conj (positionEqual T n)

theorem agreeSpec_correct (z : U) (skip n : Nat) (xs ys : List U)
    (hx : n ≤ xs.length) (hy : n ≤ ys.length) :
    (agreeSpec T skip n).holds (val2 N (tuple (T := T) z xs) (tuple (T := T) z ys)) ↔
      ∀ i, (hi : i < n) → i ≠ skip →
        xs[i]'(Nat.lt_of_lt_of_le hi hx) = ys[i]'(Nat.lt_of_lt_of_le hi hy) := by
  induction n with
  | zero =>
    simp only [agreeSpec,ClassTemplate.holds_neg,ClassTemplate.holds_atom,ClassFormula.holds,not_false_eq_true]
    exact ⟨fun _ i hi => (Nat.not_lt_zero i hi).elim,fun _ => True.intro⟩
  | succ n ih =>
    by_cases e : n = skip
    · rw [agreeSpec,if_pos e,ih (by omega) (by omega)]
      exact ⟨fun h i hi hn => h i (by omega) hn,fun h i hi hn => h i (by omega) hn⟩
    · rw [agreeSpec,if_neg e,ClassTemplate.holds_conj,ih (by omega) (by omega),
        positionEqual_correct T z xs ys n (by omega) (by omega)]
      constructor
      · rintro ⟨h₁,h₂⟩ i hi hn
        by_cases he : i = n
        · subst i
          exact h₂
        · exact h₁ i (by omega) hn
      · intro h
        exact ⟨fun i hi hn => h i (by omega) hn,h n (by omega) e⟩

end Mereology.AmbientTreeAggregates
