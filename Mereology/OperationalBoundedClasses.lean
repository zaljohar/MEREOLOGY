import Mereology.OperationalNameOrder
import Mereology.OperationalOrderChoice

namespace Mereology.Paired.CoreRestriction

universe u
variable {D : Type u} {M : Structure D}

private def stageLabel :
    {f : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      f.realize M v ↔ ∃ X, M.labels (v 0) X ∧ M.Stage (v 2) X} := by
  quote_paired_open 2

private def selectionSlot (i : Nat) : Nat := if i = 0 then 0 else 2*i+1

private theorem selectionSlot_injective : Function.Injective selectionSlot := by
  intro a b h
  unfold selectionSlot at h
  split at h <;> split at h <;> omega

private def selectionVal (v : Nat → D) (t : D) : Nat → D :=
  fun i => if i = 2 then t else v (i / 2)

private theorem bounded_selection_correct (f : Formula) (v : Nat → D) (t x : D) :
    ((f.reindex selectionSlot).conj stageLabel.{u}.val).realize M (assign (selectionVal v t) 0 x) ↔
      f.realize M (assign v 0 x) ∧ ∃ X, M.labels x X ∧ M.Stage t X := by
  simp only [Formula.realize,stageLabel.property]
  refine and_congr ?_ (by simp [selectionVal, assign])
  rw [Formula.reindex_correct M _ selectionSlot_injective]
  have e : assign (selectionVal v t) 0 x ∘ selectionSlot = assign v 0 x := by
    funext i
    by_cases hi : i = 0
    · simp [hi,selectionSlot]
    · have h0 : 2*i+1 ≠ 0 := by omega
      have h2 : 2*i+1 ≠ 2 := by omega
      simp [selectionSlot,selectionVal,assign,hi,h2]
      congr 1
      omega
  rw [e]

private theorem class_selection {E : Type u} (K : LanguageStructure E) (d a : E) :
    Definable₁ K (fun q => K.IsGraphCode d q ∧ K.AtomicPart q a) := by
  first_order

variable (T : BaseTheory M) {d : Domain M} (hd : (model M).Empty d)

/-- A class in the graph quotient is already a set if each member has
some graph name whose labeled aggregate lies inside one fixed stage. -/
theorem set_of_class_at_cutoff
    (A : Core.Classes (model M) d) (t : Domain M) (ht : (model M).Empty t)
    (hBound : ∀ X : (core T).Sets hd, ((core T).quotientModel hd).inClass X A →
      ∃ q, ∃ hq : (model M).IsGraphCode d q, (core T).mkSet hd q hq = X ∧
        ∃ Y : Domain M, (model M).labels q Y ∧ M.Stage t.val Y.val) :
    ∃ Y : (core T).Sets hd, ∀ X : (core T).Sets hd,
      ((core T).quotientModel hd).mem X Y ↔ ((core T).quotientModel hd).inClass X A := by
  obtain ⟨f,v,hf⟩ := paired_unary (class_selection (model M) d A.val)
  obtain ⟨Y,hY⟩ := set_of_paired_selection T hd ((f.reindex selectionSlot).conj stageLabel.{u}.val)
    (selectionVal v t.val) t ht (fun q _ hq => by
      obtain ⟨h1,X,hlabel,hStage⟩ := (bounded_selection_correct f v t.val q).mp hq
      obtain ⟨hv,hCode,_⟩ := (hf q).mp h1
      let X' : Domain M := ⟨X,labeled_valid ⟨q,hlabel⟩⟩
      exact ⟨hv,hCode,graph_code_below_stage T ⟨X',hlabel,hStage⟩⟩)
  refine ⟨Y,fun X => (hY X).trans ⟨?_,?_⟩⟩
  · rintro ⟨q,hq,hf',he⟩
    obtain ⟨hv,_,hA⟩ := (hf q.val).mp ((bounded_selection_correct f v t.val q.val).mp hf').1
    rw [← he]
    exact hA
  · intro hX
    obtain ⟨q,hq,he,Z,hZ,hStage⟩ := hBound X hX
    refine ⟨q,hq,(bounded_selection_correct f v t.val q.val).mpr ⟨?_,Z.val,hZ,hStage⟩,he⟩
    exact (hf q.val).mpr ⟨q.property,hq,by
      change ((core T).quotientModel hd).inClass ((core T).mkSet hd q hq) A
      rwa [he]⟩

end Mereology.Paired.CoreRestriction
