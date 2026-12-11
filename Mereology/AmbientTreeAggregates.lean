import Mereology.AmbientFiniteTrees
import Mereology.PairedTheory

namespace Mereology.AmbientTreeAggregates

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (P : ClassTemplate N [.set])

open AmbientFiniteTrees (Tree branch treeSpec treeSpec_correct)
open ClassTemplate (val1)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1

def Aggregate :=
  {C : Cl // (∃ x : U, N.inClass x C) ∧ ∀ x, N.inClass x C → Tree T P x}

def covers (A : Aggregate T P) (x : U) : Prop := N.inClass x A.val

theorem ext {A B : Aggregate T P} (h : ∀ x, covers T P A x ↔ covers T P B x) : A = B :=
  Subtype.ext (T.classExtensionality A.val B.val h)

theorem represent (F : ClassTemplate N [.set]) (hExists : ∃ x, F.holds (val1 N x))
    (hTree : ∀ x, F.holds (val1 N x) → Tree T P x) :
    ∃ A : Aggregate T P, ∀ x, covers T P A x ↔ F.holds (val1 N x) := by
  obtain ⟨C,hC⟩ := ClassTemplate.comprehension T F
  exact ⟨⟨C,hExists.imp (fun x => (hC x).mpr),fun x hx => hTree x ((hC x).mp hx)⟩, hC⟩

private def elem (x : Variable .set Γ) (a : Variable .class Γ) : ClassTemplate N Γ :=
  .atom (.classMem x a)

@[simp] private theorem holds_elem (x : Variable .set Γ) (a : Variable .class Γ)
    (v : N.Valuation Γ) : (elem x a).holds v ↔ N.inClass (v .set x) (v .class a) :=
  ClassTemplate.holds_atom ..

theorem trace (C : Cl) (h : ∃ x, N.inClass x C ∧ Tree T P x) :
    ∃ A : Aggregate T P, ∀ x, covers T P A x ↔ N.inClass x C ∧ Tree T P x := by
  let F : ClassTemplate N [.set] := (((elem v1 v0).conj ((treeSpec T P).at1 v1))).fix (s := .class) C
  have spec (x : U) : F.holds (val1 N x) ↔ N.inClass x C ∧ Tree T P x := by
    simp only [F, ClassTemplate.holds_fix, ClassTemplate.holds_conj, holds_elem,
      ClassTemplate.holds_at1, val1, TwoSortedModel.Valuation.push]
    exact and_congr Iff.rfl (treeSpec_correct T P x)
  obtain ⟨A,hA⟩ := represent T P F (h.imp fun x => (spec x).mpr)
    (fun x hx => ((spec x).mp hx).2)
  exact ⟨A,fun x => (hA x).trans (spec x)⟩

private def listedSpec : List U → ClassTemplate N [.set]
  | [] => .atom .falsum
  | x :: xs =>
    ((ClassTemplate.atom (.setEq v1 v0)).fix (s := .set) x).disj (listedSpec xs)

private theorem listedSpec_correct (xs : List U) (x : U) :
    (listedSpec (N := N) xs).holds (val1 N x) ↔ x ∈ xs := by
  induction xs with
  | nil => simp [listedSpec, ClassFormula.holds]
  | cons a as ih =>
    simp only [listedSpec, ClassTemplate.holds_disj, ClassTemplate.holds_fix,
      ClassTemplate.holds_atom, ClassFormula.holds, val1,
      TwoSortedModel.Valuation.push, List.mem_cons]
    exact or_congr Iff.rfl ih

/-- Every nonempty external finite list of ambient trees represents an
aggregate. Multiplicity and order have no effect on its support. -/
theorem finite_aggregate (xs : List U) (hne : ∃ x, x ∈ xs)
    (htree : ∀ x ∈ xs, Tree T P x) :
    ∃ A : Aggregate T P, ∀ x, covers T P A x ↔ x ∈ xs := by
  obtain ⟨A,hA⟩ := represent T P (listedSpec xs)
    (hne.imp fun x => (listedSpec_correct xs x).mpr)
    (fun x hx => htree x ((listedSpec_correct xs x).mp hx))
  exact ⟨A,fun x => (hA x).trans (listedSpec_correct xs x)⟩

private theorem singleton_exists {x : U} (hx : Tree T P x) :
    ∃ A : Aggregate T P, ∀ y, covers T P A y ↔ y = x := by
  let F : ClassTemplate N [.set] := (ClassTemplate.atom (.setEq v1 v0)).fix (s := .set) x
  have hF (y : U) : F.holds (val1 N y) ↔ y = x := by
    simp only [F, ClassTemplate.holds_fix, ClassTemplate.holds_atom, ClassFormula.holds,
      val1, TwoSortedModel.Valuation.push]
  obtain ⟨A,hA⟩ := represent T P F ⟨x,(hF x).mpr rfl⟩ (fun y hy => ((hF y).mp hy).symm ▸ hx)
  exact ⟨A,fun y => (hA y).trans (hF y)⟩

noncomputable def singleton {x : U} (hx : Tree T P x) : Aggregate T P :=
  (singleton_exists T P hx).choose

theorem singleton_covers {x : U} (hx : Tree T P x) (y : U) :
    covers T P (singleton T P hx) y ↔ y = x := (singleton_exists T P hx).choose_spec y

def model (labels : Aggregate T P → Aggregate T P → Prop) : Paired.Structure (Aggregate T P) where
  labels := labels
  part A B := ∀ x, covers T P A x → covers T P B x
  pair A B Q := ∃ a b, (∀ x, covers T P A x ↔ x = a) ∧
    (∀ x, covers T P B x ↔ x = b) ∧ (∀ x, covers T P Q x ↔ x = branch T a b)

variable {T P}
variable (labels : Aggregate T P → Aggregate T P → Prop)
local notation "K" => model T P labels

theorem singleton_atom {x : U} (hx : Tree T P x) :
    (K).toLanguageStructure.Atom (singleton T P hx) := by
  intro A hA
  obtain ⟨a,ha⟩ := A.property.1
  have e := (singleton_covers T P hx a).mp (hA a ha)
  subst a
  exact ext T P fun y => ⟨hA y,fun hy => ((singleton_covers T P hx y).mp hy).symm ▸ ha⟩

theorem atom_exists_singleton {A : Aggregate T P} (hA : (K).toLanguageStructure.Atom A) :
    ∃ x, ∃ hx : Tree T P x, A = singleton T P hx := by
  obtain ⟨x,hx⟩ := A.property.1
  refine ⟨x,A.property.2 x hx,?_⟩
  symm
  exact hA _ (fun y hy => ((singleton_covers T P _ y).mp hy).symm ▸ hx)

theorem singleton_part {A : Aggregate T P} {x : U} (hx : Tree T P x) :
    (K).part (singleton T P hx) A ↔ covers T P A x :=
  ⟨fun h => h x ((singleton_covers T P hx x).mpr rfl),
   fun h y hy => ((singleton_covers T P hx y).mp hy).symm ▸ h⟩

theorem singleton_atomicPart {A : Aggregate T P} {x : U} (hx : Tree T P x) :
    (K).toLanguageStructure.AtomicPart (singleton T P hx) A ↔ covers T P A x :=
  ⟨fun h => (singleton_part labels hx).mp h.2,
   fun h => ⟨singleton_atom labels hx,(singleton_part labels hx).mpr h⟩⟩

theorem pair_singleton {a b p : U} (ha : Tree T P a) (hb : Tree T P b) (hp : Tree T P p) :
    (K).pair (singleton T P ha) (singleton T P hb) (singleton T P hp) ↔ p = branch T a b := by
  constructor
  · rintro ⟨x,y,hx,hy,h⟩
    have ex := (hx a).mp ((singleton_covers T P ha a).mpr rfl)
    have ey := (hy b).mp ((singleton_covers T P hb b).mpr rfl)
    exact (h p).mp ((singleton_covers T P hp p).mpr rfl) |>.trans (by rw [ex, ey])
  · rintro rfl
    exact ⟨a,b,singleton_covers T P ha,singleton_covers T P hb,singleton_covers T P hp⟩

theorem edge_iff {A : Aggregate T P} {a b : U} (ha : Tree T P a) (hb : Tree T P b) :
    (K).Edge A (singleton T P ha) (singleton T P hb) ↔ covers T P A (branch T a b) := by
  let hc := AmbientFiniteTrees.tree_branch T ha hb
  constructor
  · rintro ⟨Q,hQ,hpart⟩
    obtain ⟨p,hp,rfl⟩ := atom_exists_singleton labels hpart.1
    exact (pair_singleton labels ha hb hp).mp hQ ▸ (singleton_atomicPart labels hp).mp hpart
  · intro h
    exact ⟨singleton T P hc,(pair_singleton labels ha hb hc).mpr rfl,
      (singleton_atomicPart labels hc).mpr h⟩

theorem stageAtom_iff_tree {t : Aggregate T P} {base : U}
    (hBase : ∀ a, (K).StageBase t a ↔
      ∃ x, ∃ hx : Tree T P x, N.mem x base ∧ a = singleton T P hx)
    (hNonempty : ∃ x, N.mem x base)
    (hBaseTree : ∀ x, N.mem x base → Tree T P x)
    {x : U} (hx : Tree T P x) :
    (K).StageAtom t (singleton T P hx) ↔
      Tree T (AmbientFiniteTrees.setMemSpec base) x := by
  constructor
  · intro hs C hC
    obtain ⟨y, hy⟩ := hNonempty
    obtain ⟨Z,hZ⟩ := trace T P C ⟨y,hC.1 y ((AmbientFiniteTrees.setMemSpec_correct base y).mpr hy),
      hBaseTree y hy⟩
    have hClosed : (K).StageClosed t Z := by
      constructor
      · intro a ha
        obtain ⟨u, hu, huBase, rfl⟩ := (hBase a).mp ha
        exact (singleton_atomicPart labels hu).mpr ((hZ u).mpr
          ⟨hC.1 u ((AmbientFiniteTrees.setMemSpec_correct base u).mpr huBase),hu⟩)
      · intro a b q ha hb hq
        obtain ⟨u, hu, rfl⟩ := atom_exists_singleton labels ha.1
        obtain ⟨v, hv, rfl⟩ := atom_exists_singleton labels hb.1
        obtain ⟨a,b,hA,hB,hQ⟩ := hq
        have ea := (hA u).mp ((singleton_covers T P hu u).mpr rfl)
        have eb := (hB v).mp ((singleton_covers T P hv v).mpr rfl)
        subst a
        subst b
        let w := AmbientFiniteTrees.tree_branch T hu hv
        have hEq : q = singleton T P w :=
          ext T P (fun y => (hQ y).trans (singleton_covers T P w y).symm)
        subst q
        exact (singleton_atomicPart labels w).mpr ((hZ _).mpr
          ⟨hC.2 u v ((hZ u).mp ((singleton_atomicPart labels hu).mp ha)).1
            ((hZ v).mp ((singleton_atomicPart labels hv).mp hb)).1,w⟩)
    exact ((hZ x).mp ((singleton_atomicPart labels hx).mp (hs.2 Z hClosed))).1
  · intro h
    refine ⟨singleton_atom labels hx,fun Z hZ => (singleton_atomicPart labels hx).mpr ?_⟩
    apply h Z.val
    constructor
    · intro a ha
      have ham := (AmbientFiniteTrees.setMemSpec_correct base a).mp ha
      exact (singleton_atomicPart labels (hBaseTree a ham)).mp
        (hZ.1 _ ((hBase _).mpr ⟨a,hBaseTree a ham,ham,rfl⟩))
    · intro a b ha hb
      have haT := Z.property.2 a ha
      have hbT := Z.property.2 b hb
      have hqT := AmbientFiniteTrees.tree_branch T haT hbT
      exact (singleton_atomicPart labels hqT).mp
        (hZ.2 _ _ _ ((singleton_atomicPart labels haT).mpr ha)
          ((singleton_atomicPart labels hbT).mpr hb) ((pair_singleton labels haT hbT hqT).mpr rfl))

/-- If the base leaves of a cutoff are an ambient nonempty set, the
whole stage has a single ambient set of supporting tokens. -/
theorem stage_support_set {t : Aggregate T P} {base : U}
    (hBase : ∀ a, (K).StageBase t a ↔
      ∃ x, ∃ hx : Tree T P x, N.mem x base ∧ a = singleton T P hx)
    (hNonempty : ∃ x, N.mem x base)
    (hBaseTree : ∀ x, N.mem x base → Tree T P x) :
    ∃ S, (∀ x, N.mem x S → Tree T P x) ∧
      ∀ A, (K).Stage t A ↔ ∀ x, covers T P A x → N.mem x S := by
  obtain ⟨S,hS⟩ := AmbientFiniteTrees.tree_set_exists T base
  obtain ⟨C,hC⟩ := ClassTemplate.comprehension T (treeSpec T P)
  have hc (x : U) : N.inClass x C ↔ Tree T P x :=
    (hC x).trans (treeSpec_correct T P x)
  have hClosed : AmbientFiniteTrees.Closed T (AmbientFiniteTrees.setMemSpec base) C :=
    ⟨fun x hx => (hc x).mpr (hBaseTree x ((AmbientFiniteTrees.setMemSpec_correct base x).mp hx)),
     fun a b ha hb => (hc _).mpr (AmbientFiniteTrees.tree_branch T ((hc a).mp ha) ((hc b).mp hb))⟩
  refine ⟨S, fun x hx => (hc x).mp ((hS x).mp hx C hClosed),fun A => ⟨?_,?_⟩⟩
  · intro hA x hx
    have ht := A.property.2 x hx
    exact (hS x).mpr ((stageAtom_iff_tree labels hBase hNonempty hBaseTree ht).mp
      (hA _ ((singleton_atomicPart labels ht).mpr hx)))
  · intro hA a ha
    obtain ⟨x,hx,rfl⟩ := atom_exists_singleton labels ha.1
    exact (stageAtom_iff_tree labels hBase hNonempty hBaseTree hx).mpr
      ((hS x).mp (hA _ ((singleton_atomicPart labels hx).mp ha)))

end Mereology.AmbientTreeAggregates
