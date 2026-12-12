import Mereology.PairedCompleteness.AlphaNormalization
import Mereology.PairedCompleteness.AtomicDiagram
import Mereology.PairedCompleteness.ClosureTransfer
import Mereology.PairedCompleteness.LogicalDiagram
import Mereology.PairedCompleteness.RestrictedModel

namespace Mereology.Paired

open Henkin

private def evenParameters : ParameterPool where
  accepts n := n % 2 = 0
  fresh n := ⟨2*n, by omega, by omega⟩

private def acceptedDiagram (Ax : Formula → Prop) (h : SyntacticallyConsistent Ax) :
    RestrictedSaturated (Positive evenParameters Ax) evenParameters.accepts
      (Regular evenParameters.accepts) where
  inhabited := ⟨0,rfl⟩
  good_equal hg := ⟨hg.1.resolve_right id, hg.2.resolve_right id⟩
  good_part hg := ⟨hg.1.resolve_right id, hg.2.resolve_right id⟩
  good_labels hg := ⟨hg.1.resolve_right id, hg.2.resolve_right id⟩
  good_pair hg := ⟨hg.1.resolve_right id,hg.2.1.resolve_right id,hg.2.2.resolve_right id⟩
  good_neg hg := hg
  good_conj hg := hg
  good_instantiate hg hy _ := regular_witness hg hy
  eq_refl := positive_eq_refl evenParameters Ax h
  eq_symm := positive_eq_symm evenParameters Ax h
  eq_trans ha _ hc := positive_eq_trans evenParameters Ax h ha hc
  part_congr := positive_part_congr evenParameters Ax h
  labels_congr := positive_labels_congr evenParameters Ax h
  pair_congr := positive_pair_congr evenParameters Ax h
  neg_iff hg := positive_neg_iff evenParameters Ax h hg
  conj_iff hg := positive_conj_iff evenParameters Ax h hg.1 hg.2
  witness {x p} hg he := by
    obtain ⟨y,hy,hyb,hp⟩ := positive_witness evenParameters Ax h he
    exact ⟨y,instantiate x y p,hy,regular_witness hg hy,instantiate_substitution x y p hyb,hp⟩
  exists_intro hg _ _ := positive_exists_intro evenParameters Ax h hg
  fresh_alias := positive_fresh_alias evenParameters Ax h 1 (by change ¬ 1 % 2 = 0; decide)

/-- Non-derivability of contradiction in the original paired calculus
gives a model of the exact closed nonlogical axioms. We first transfer
to provable, odd-binder normal forms and then construct the model from
the saturated regular fragment. -/
theorem model_of_syntacticallyConsistent {Ax : Formula → Prop}
    (initial : SyntacticallyConsistent Ax) (hClosed : ∀ f, Ax f → ∀ i, ¬ f.Free i) :
    ∃ (D : Type) (M : Structure D), Nonempty D ∧ ∀ p, Ax p → ∀ v, p.realize M v := by
  let Norm : Formula → Prop := fun q => ∃ p, Ax p ∧ q = normalizeBinders p
  have closedNorm (q : Formula) (h : Norm q) (i : Nat) : ¬ q.Free i := by
    obtain ⟨p,hp,rfl⟩ := h
    exact fun hq => hClosed p hp i ((normalizeBinders_free_iff p i).mp hq)
  have consistentNorm : SyntacticallyConsistent Norm :=
    initial.transfer_closed_axioms closedNorm (by
      rintro q ⟨p,hp,rfl⟩
      exact normalizeBinders_derives_from_axiom hp (hClosed p hp))
  let H := acceptedDiagram Norm consistentNorm
  have hN := H.realizes_closed_axioms closedNorm (by
    rintro q ⟨p,hp,rfl⟩
    have hn := normalizeBinders_regular p (hClosed p hp)
    exact ⟨hn,positive_axiom evenParameters Norm consistentNorm ⟨p,hp,rfl⟩ hn⟩)
  refine ⟨H.Names,H.model,⟨H.named 0⟩,?_⟩
  intro p hp v
  exact (normalizeBinders_realize_iff H.model v p).mp
    (hN (normalizeBinders p) ⟨p,hp,rfl⟩ v)

end Mereology.Paired
