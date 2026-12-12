import Mereology.OperationalSentence

namespace Mereology.Paired

universe u

namespace Structure

variable {D : Type u} (M : Structure D)

/-- One inhabited fibre of member types forces the same member type
for every set with the same type as the witness. -/
def Homogeneity : Prop :=
  ∀ a b, (∃ S, (∃ X, M.toLanguageStructure.Member X S) ∧
    M.toLanguageStructure.HasType S a ∧
    ∀ Y, M.toLanguageStructure.Member Y S → M.toLanguageStructure.HasType Y b) →
    ∀ A B, M.toLanguageStructure.HasType A a →
      M.toLanguageStructure.Member B A → M.toLanguageStructure.HasType B b

/-- The new tag read uses a limit-type carrier whose entire extension
is the chosen root and the selected object. -/
def PrivateLimitRead (t e z Y : D) : Prop :=
  M.toLanguageStructure.Limit e ∧ M.Stage t Y ∧
    ∃ C Z, M.TypeFibre t e C ∧ M.TypeFibre t z Z ∧ Z ≠ Y ∧
      M.toLanguageStructure.Member Z C ∧ M.toLanguageStructure.Member Y C ∧
      ∀ W, M.toLanguageStructure.Member W C → W = Z ∨ W = Y

def PrivateLimitName (X : D) : Prop :=
  ∃ t e z, M.IsType t ∧ M.IsType e ∧ M.Zero z ∧
    M.toLanguageStructure.Below e t ∧ M.toLanguageStructure.Below z t ∧ M.Stage t X ∧
    ((e = z ∧ ∀ Y, M.TypeFibre t e Y ↔ Y = X) ∨
     (M.Next z e ∧ ∀ Y, M.EmptyFibre t e Y ↔ Y = X) ∨
     (M.Next z e ∧ ∀ Y, M.NonemptyFibre t e Y ↔ Y = X) ∨
     (∀ Y, M.PrivateLimitRead t e z Y ↔ Y = X))

def PrivateLimitNaming : Prop :=
  ∀ X, M.toLanguageStructure.Labeled X → M.PrivateLimitName X

end Structure

structure PrivateLimitTheory {D : Type u} (M : Structure D) : Prop extends BaseTheory M where
  homogeneity : M.Homogeneity
  naming : M.PrivateLimitNaming

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private def quotedHomogeneity :
    {f : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      f.realize M v ↔ M.Homogeneity} := by
  quote_paired_axiom ed

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private def quotedPrivateLimitNaming :
    {f : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      f.realize M v ↔ M.PrivateLimitNaming} := by
  quote_paired_axiom ed

def homogeneitySentence : Formula := (quotedHomogeneity.{0}).val

def privateLimitNamingSentence : Formula := (quotedPrivateLimitNaming.{0}).val

theorem realize_homogeneitySentence {D : Type u} (M : Structure D) (v : Nat → D) :
    homogeneitySentence.realize M v ↔ M.Homogeneity :=
  (quotedHomogeneity.{u}).property D M v

theorem realize_privateLimitNamingSentence {D : Type u} (M : Structure D) (v : Nat → D) :
    privateLimitNamingSentence.realize M v ↔ M.PrivateLimitNaming :=
  (quotedPrivateLimitNaming.{u}).property D M v
private def slotsBound (bound : List Nat) : Formula → Bool
  | .equal i j | .part i j | .labels i j => bound.contains i && bound.contains j
  | .pair i j k => bound.contains i && bound.contains j && bound.contains k
  | .neg p => slotsBound bound p
  | .conj p q => slotsBound bound p && slotsBound bound q
  | .ex i p => slotsBound (i :: bound) p

private theorem mem_of_free_of_scoped (p : Formula) (i : Nat) (bound : List Nat)
    (h : slotsBound bound p = true) (hi : p.Free i) : i ∈ bound := by
  induction p generalizing bound with
  | equal a b | part a b | labels a b =>
    simp [slotsBound] at h
    rcases hi with rfl | rfl
    · exact h.1
    · exact h.2
  | pair a b c =>
    simp [slotsBound] at h
    rcases hi with rfl | rfl | rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  | neg p ih => exact ih bound h hi
  | conj p q ihp ihq =>
    simp [slotsBound] at h
    exact hi.elim (ihp bound h.1) (ihq bound h.2)
  | ex a p ih =>
    have hm := ih (a :: bound) h hi.2
    exact (List.mem_cons.mp hm).resolve_left hi.1

theorem homogeneitySentence_closed (i : Nat) : ¬ homogeneitySentence.Free i := by
  have h : slotsBound [] homogeneitySentence = true := by decide
  intro hi
  exact List.not_mem_nil (mem_of_free_of_scoped _ _ _ h hi)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem privateLimitNamingSentence_closed (i : Nat) : ¬ privateLimitNamingSentence.Free i := by
  have h : slotsBound [] privateLimitNamingSentence = true := by decide
  intro hi
  exact List.not_mem_nil (mem_of_free_of_scoped _ _ _ h hi)

inductive PrivateLimitAxiom : Formula → Prop where
  | base : BaseAxiom p → PrivateLimitAxiom p
  | homogeneity : PrivateLimitAxiom homogeneitySentence
  | naming : PrivateLimitAxiom privateLimitNamingSentence

theorem PrivateLimitAxiom.closed {p : Formula} (h : PrivateLimitAxiom p) (i : Nat) :
    ¬ p.Free i := by
  cases h with
  | base hb => exact hb.closed i
  | homogeneity => exact homogeneitySentence_closed i
  | naming => exact privateLimitNamingSentence_closed i

theorem PrivateLimitTheory.realize_axiom {D : Type u} {M : Structure D}
    (T : PrivateLimitTheory M) {p : Formula} (h : PrivateLimitAxiom p) (v : Nat → D) :
    p.realize M v := by
  cases h with
  | base hb => exact T.toBaseTheory.realize_base_axiom hb v
  | homogeneity => exact (realize_homogeneitySentence M v).mpr T.homogeneity
  | naming => exact (realize_privateLimitNamingSentence M v).mpr T.naming

theorem PrivateLimitTheory.consistent_of_model {D : Type u} {M : Structure D}
    (T : PrivateLimitTheory M) : SyntacticallyConsistent PrivateLimitAxiom :=
  syntactic_consistency_of_nonempty_model M T.inhabited fun _ hp v => T.realize_axiom hp v

end Mereology.Paired
