import Mereology.PairedProgram
import Mereology.AmbientTreeIndices

namespace Mereology.AmbientProfileTrees

open OrdinalStages
open AmbientTreeAggregates (singleton tuple)

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (A : RepresentedProfiles.Admission T E H)

local notation "K" => model T E H A
local notation "P" => leaves T E H A

/-- Compile any finite paired formula to internal syntax and an actual
truth table, and prove agreement with stage satisfaction on decoded inputs. -/
theorem finite_satisfaction (C : Paired.BaseTheory K)
    {t w : Aggregate T E H A} {bound : U}
    (hs : ∀ X, (K).Stage t X ↔ ∀ x, AmbientTreeAggregates.covers T P X x → N.mem x bound)
    (J : AmbientTreeAggregates.FiniteIndices (labels T E H A) w)
    {z : U} (hz : AmbientFiniteTrees.Tree T P z) (hZero : J.token 0 = z)
    (hLeaf : ∃ x, z = AmbientFiniteTrees.leaf T x) (hType : (K).IsType (singleton T P hz))
    (I B : Aggregate T E H A) (hCodes : (K).StageCodes t I B)
    (f : Paired.Formula) (m : Nat) (hf : f.Fits m) :
    ∃ F Q, ∃ r : Aggregate T E H A,
      (K).FormulaCode (singleton T P hz) w
        (fun j : Fin 7 => singleton T P (J.valid j.val)) F r (singleton T P (J.valid m)) ∧
      (K).TruthTable t (singleton T P hz) w (fun j : Fin 7 => singleton T P (J.valid j.val))
        I B F r (singleton T P (J.valid m)) Q ∧
      ∀ (xs : List U), xs.length = m → ∀ (v : Nat → {X // (K).Stage t X}),
        DecodedAssignment T E H A t I B xs v →
        ∀ ht : AmbientFiniteTrees.Tree T P (tuple (T := T) z xs),
          ((K).Edge Q r (singleton T P ht) ↔ f.realize ((K).atStage t) v) := by
  let n := f.lineCount - 1
  have hp := f.lineCount_pos
  have hn : n+1 = f.lineCount := by dsimp [n]; omega
  let program := fun i : Fin (n+1) => (f.emit 0)[i.val]'(by simpa [hn] using i.isLt)
  have hWidth (i : Fin (n+1)) : ∀ j ∈ (program i).positions, j < m :=
    (f.emit_valid hf 0 i.val (by simpa [hn] using i.isLt)).1
  have hRefs (i : Fin (n+1)) : ∀ j ∈ (program i).references, j < i.val :=
    fun j hj => by simpa only [Nat.zero_add] using ((f.emit_valid hf 0 i.val (by simpa [hn] using i.isLt)).2 j hj).2
  obtain ⟨F,Q,hF,hQ,hLine⟩ := numeric_program_table T E H A C hs J hz hZero hLeaf hType
    I B m program hWidth hRefs
  have hMeaning : programMeaning program n = f := by
    let read := fun i => if h : i < n+1 then program ⟨i,h⟩ else .equal 0 0
    have hRead (i : Nat) (hi : i < (f.emit 0).length) : read (0+i) = (f.emit 0)[i] := by
      simp only [read,Nat.zero_add,dif_pos (by simpa [hn] using hi : i < n+1),program]
    have hEq (i : Nat) (_ : 0 ≤ i) (hi : i < 0+f.lineCount) :
        programMeaning program i = instructionMeaning
          (fun j => if j < i then programMeaning program j else .neg (.equal 0 0)) (read i) := by
      have hi' : i < n+1 := by simpa [hn] using hi
      rw [programMeaning,dif_pos hi']
      simp only [read,dif_pos hi']
      rfl
    simpa [n] using f.emit_recovers 0 read (programMeaning program) hRead hEq
  refine ⟨F,Q,singleton T P (J.valid n),hF,hQ,?_⟩
  intro xs hlen v hv ht
  exact (hLine ⟨n,by omega⟩ _ ht).trans
    ((programRow_realizes T E H A hs I B hCodes m program hWidth hRefs n
      (by omega) xs hlen v hv).trans (hMeaning ▸ Iff.rfl))

end Mereology.AmbientProfileTrees
