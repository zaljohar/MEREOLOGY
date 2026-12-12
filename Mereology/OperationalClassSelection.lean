import Mereology.OperationalBoundedClasses

namespace Mereology.Paired.CoreRestriction

universe u
variable {D : Type u} {M : Structure D}

private def markerSlot (i : Nat) : Nat := if i = 0 then 0 else i+1

private theorem markerSlot_injective : Function.Injective markerSlot := by
  intro a b h
  unfold markerSlot at h
  split at h <;> split at h <;> omega

private def markerSelection (f : Formula) : Formula :=
  .neg (.conj (.neg (.equal 0 1)) (.neg (f.reindex markerSlot)))

private def markerVal (v : Nat → D) (d : D) : Nat → D :=
  fun j => if j = 1 then d else v (j-1)

private theorem markerSelection_correct (f : Formula) (v : Nat → D) (d a : D) :
    (markerSelection f).realize M (assign (markerVal v d) 0 a) ↔
      a = d ∨ f.realize M (assign v 0 a) := by
  classical
  have e : assign (markerVal v d) 0 a ∘ markerSlot = assign v 0 a := by
    funext i
    by_cases hi : i = 0
    · simp [markerSlot,hi]
    · simp [markerSlot,markerVal,hi,assign]
  simp only [markerSelection,Formula.realize,Formula.reindex_correct _ _ markerSlot_injective,e]
  by_cases h : a = d <;> simp [markerVal,assign,h]

variable (T : BaseTheory M) {d : Domain M} (hd : (model M).Empty d)

/-- A paired formula selecting exactly a saturated class of graph codes
defines a class of the restricted graph quotient. -/
theorem class_of_paired_selection (f : Formula) (v : Nat → D)
    (hCodes : ∀ q, M.toLanguageStructure.Atom q →
      f.realize M (assign v 0 q) → ∃ hv : Valid M q, (model M).IsGraphCode d ⟨q,hv⟩)
    (hSat : ∀ q r : Domain M, (model M).EquivalentCodes d q r →
      (f.realize M (assign v 0 q.val) ↔ f.realize M (assign v 0 r.val))) :
    ∃ A : Core.Classes (model M) d, ∀ q (hq : (model M).IsGraphCode d q),
      ((core T).quotientModel hd).inClass ((core T).mkSet hd q hq) A ↔
        f.realize M (assign v 0 q.val) := by
  have hAtom := ((empty_iff T d).mp hd).1.1
  obtain ⟨s,hs⟩ := T.atomicComprehension (markerSelection f) (markerVal v d.val)
    ⟨d.val,hAtom,(markerSelection_correct f v d.val d.val).mpr (.inl rfl)⟩
  have read (q : D) : M.toLanguageStructure.AtomicPart q s ↔
      M.toLanguageStructure.Atom q ∧ (q = d.val ∨ f.realize M (assign v 0 q)) :=
    (hs q).trans (and_congr Iff.rfl (markerSelection_correct f v d.val q))
  let S : Domain M := ⟨s,fun q hq => by
    rcases ((read q).mp hq).2 with rfl | h
    · exact ((empty_iff T d).mp hd).2
    · obtain ⟨hv,_⟩ := hCodes q hq.1 h
      exact hv q ⟨hq.1,T.partRefl q⟩⟩
  have hdPart : (model M).AtomicPart d S :=
    (atomicPart_iff T d S).mpr ((read d.val).mpr ⟨hAtom,.inl rfl⟩)
  have hgraph (q : Domain M) (hq : (model M).IsGraphCode d q) :
      (model M).AtomicPart q S ↔ f.realize M (assign v 0 q.val) := by
    rw [atomicPart_iff T,read]
    have hn : q.val ≠ d.val := by
      intro h
      obtain ⟨X,hX⟩ := graph_code_label hq
      exact hd.2 ⟨X, (Subtype.ext h : q = d) ▸ hX⟩
    exact ⟨fun h => h.2.resolve_left hn, fun h =>
      ⟨(atom_iff T q).mp (graph_code_atom T hq),.inr h⟩⟩
  refine ⟨⟨S,hdPart,?_,?_⟩,hgraph⟩
  · intro q hq
    have hr := (atomicPart_iff T q S).mp hq
    rcases ((read q.val).mp hr).2 with h | h
    · exact .inl (Subtype.ext h)
    · obtain ⟨_,hc⟩ := hCodes q.val hr.1 h
      exact .inr hc
  · intro q r he
    obtain ⟨a,b,c,e,f,g,hq,hr,hs⟩ := he
    have hEq : (model M).EquivalentCodes d q r := ⟨a,b,c,e,f,g,hq,hr,hs⟩
    exact (hgraph q ⟨a,b,c,hq⟩).trans ((hSat q r hEq).trans (hgraph r ⟨e,f,g,hr⟩).symm)

end Mereology.Paired.CoreRestriction
