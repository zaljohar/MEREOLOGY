import Mereology.PairedCompleteness.Structural
namespace Mereology.Paired

/-- A derivation uses only finitely many of its closed axioms. Carry
that finite list in the context without changing eigenvariables. -/
theorem Derives.finite_closed_context {Ax By : Formula → Prop}
    {Γ : List Formula} {p : Formula} (h : Derives By Γ p)
    (closed : ∀ q, By q → ∀ i, ¬ q.Free i) :
    ∃ Δ : List Formula, (∀ q ∈ Δ, By q) ∧ Derives Ax (Γ ++ Δ) p := by
  have merge {Γ : List Formula} {p q : Formula}
      (hp : ∃ Δ : List Formula, (∀ f ∈ Δ, By f) ∧ Derives Ax (Γ ++ Δ) p)
      (hq : ∃ Δ : List Formula, (∀ f ∈ Δ, By f) ∧ Derives Ax (Γ ++ Δ) q) :
      ∃ Δ : List Formula, (∀ f ∈ Δ, By f) ∧
        Derives Ax (Γ ++ Δ) p ∧ Derives Ax (Γ ++ Δ) q := by
    obtain ⟨Δ,hΔ,hp⟩ := hp
    obtain ⟨Δ',hΔ',hq⟩ := hq
    have hAll : ∀ f ∈ Δ ++ Δ', By f :=
      fun f hf => (List.mem_append.mp hf).elim (hΔ f) (hΔ' f)
    refine ⟨Δ ++ Δ',hAll,?_,?_⟩
    · apply hp.weaken_closed
      · intro f hf
        exact List.mem_append.mpr ((List.mem_append.mp hf).imp id (List.mem_append_left _))
      · intro f hf hn
        exact closed f (hAll f ((List.mem_append.mp hf).resolve_left
          (fun hΓ => hn (List.mem_append_left _ hΓ))))
    · apply hq.weaken_closed
      · intro f hf
        exact List.mem_append.mpr ((List.mem_append.mp hf).imp id (List.mem_append_right _))
      · intro f hf hn
        exact closed f (hAll f ((List.mem_append.mp hf).resolve_left
          (fun hΓ => hn (List.mem_append_left _ hΓ))))
  induction h with
  | hyp h => exact ⟨[],by simp,by simpa using (Derives.hyp (Axioms := Ax) h)⟩
  | @axiomRule f Γ h =>
    exact ⟨[f],by simpa, .hyp (List.mem_append_right _ (by simp))⟩
  | conjIntro _ _ ih ih' =>
    obtain ⟨Δ,hΔ,hp,hq⟩ := merge ih ih'
    exact ⟨Δ,hΔ,.conjIntro hp hq⟩
  | conjLeft _ ih =>
    obtain ⟨Δ,hΔ,h⟩ := ih
    exact ⟨Δ,hΔ,.conjLeft h⟩
  | conjRight _ ih =>
    obtain ⟨Δ,hΔ,h⟩ := ih
    exact ⟨Δ,hΔ,.conjRight h⟩
  | negIntro _ ih =>
    obtain ⟨Δ,hΔ,h⟩ := ih
    exact ⟨Δ,hΔ,.negIntro h⟩
  | contradiction _ _ ih ih' =>
    obtain ⟨Δ,hΔ,hp,hq⟩ := merge ih ih'
    exact ⟨Δ,hΔ,.contradiction hp hq⟩
  | classicalRule _ ih =>
    obtain ⟨Δ,hΔ,h⟩ := ih
    exact ⟨Δ,hΔ,.classicalRule h⟩
  | reflexivity => exact ⟨[],by simp,.reflexivity⟩
  | equality hs _ _ ih ih' =>
    obtain ⟨Δ,hΔ,hp,hq⟩ := merge ih ih'
    exact ⟨Δ,hΔ,.equality hs hp hq⟩
  | exIntro hs _ ih =>
    obtain ⟨Δ,hΔ,h⟩ := ih
    exact ⟨Δ,hΔ,.exIntro hs h⟩
  | @exElim Γ i p q hf hq _ _ ih ih' =>
    obtain ⟨Δ,hΔ,hp⟩ := ih
    obtain ⟨Δ',hΔ',hr⟩ := ih'
    have hAll : ∀ f ∈ Δ ++ Δ', By f :=
      fun f hm => (List.mem_append.mp hm).elim (hΔ f) (hΔ' f)
    refine ⟨Δ ++ Δ',hAll, .exElim (p := p) (fun f hm => (List.mem_append.mp hm).elim
      (hf f) (fun hm => closed f (hAll f hm) i)) hq ?_ ?_⟩
    · apply hp.weaken_closed
      · intro f hm
        exact List.mem_append.mpr ((List.mem_append.mp hm).imp id (List.mem_append_left _))
      · intro f hm hn
        exact closed f (hAll f ((List.mem_append.mp hm).resolve_left
          (fun hΓ => hn (List.mem_append_left _ hΓ))))
    · change Derives Ax ((p :: Γ) ++ (Δ ++ Δ')) q
      apply hr.weaken_closed
      · intro f hm
        exact List.mem_append.mpr ((List.mem_append.mp hm).imp id (List.mem_append_right _))
      · intro f hm hn
        exact closed f (hAll f ((List.mem_append.mp hm).resolve_left
          (fun hΓ => hn (List.mem_append_left _ hΓ))))

/-- Replacing closed axioms by closed theorems preserves
nonderivability of contradiction. -/
theorem SyntacticallyConsistent.transfer_closed_axioms {Ax By : Formula → Prop}
    (h : SyntacticallyConsistent Ax) (closed : ∀ q, By q → ∀ i, ¬ q.Free i)
    (proves : ∀ q, By q → Derives Ax [] q) : SyntacticallyConsistent By := by
  intro bad
  obtain ⟨Δ,hΔ,bot⟩ := bad.finite_closed_context (Ax := Ax) closed
  change Derives Ax Δ Formula.falsum at bot
  apply h
  induction Δ with
  | nil => exact bot
  | cons q Δ ih =>
    exact ih (fun p hp => hΔ p (List.mem_cons_of_mem _ hp))
      (Derives.closed_cut (proves q (hΔ q (by simp))) bot
        fun p hp => closed p (hΔ p (List.mem_cons_of_mem _ hp)))

end Mereology.Paired
