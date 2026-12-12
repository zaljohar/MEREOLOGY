import Mereology.PairedCompleteness.Regular
namespace Mereology.Paired.Henkin

structure ParameterPool where
  accepts : Nat → Prop
  fresh : ∀ n, ∃ i, accepts i ∧ n ≤ i

variable (V : ParameterPool) (Ax : Formula → Prop)

private noncomputable def witnessSlot (Γ : List Formula) (x : Nat) (p : Formula) : Nat :=
  (V.fresh (1 + x + bound p + (Γ.map bound).foldr Nat.max 0)).choose

private theorem bound_of_context {Γ : List Formula} {f : Formula} (hf : f ∈ Γ) :
    bound f ≤ (Γ.map bound).foldr Nat.max 0 := by
  induction Γ with
  | nil => simp at hf
  | cons q Γ ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih hf) (Nat.le_max_right ..)

private theorem witnessSlot_spec (Γ : List Formula) (x : Nat) (p : Formula) :
    V.accepts (witnessSlot V Γ x p) ∧ x < witnessSlot V Γ x p ∧
    bound p ≤ witnessSlot V Γ x p ∧ witnessSlot V Γ x p ≠ 0 ∧
    ∀ f ∈ Γ, ¬ f.Free (witnessSlot V Γ x p) := by
  obtain ⟨hv,h⟩ := (V.fresh (1 + x + bound p + (Γ.map bound).foldr Nat.max 0)).choose_spec
  change V.accepts (witnessSlot V Γ x p) at hv
  change 1 + x + bound p + (Γ.map bound).foldr Nat.max 0 ≤ witnessSlot V Γ x p at h
  refine ⟨hv,by omega,by omega,by omega,?_⟩
  intro f hf hfree
  have hb := bound_of_context hf
  have hh := lt_bound_of_free hfree
  omega

private noncomputable def addTrue (Γ : List Formula) (f : Formula) : List Formula :=
  match f with
  | .ex x p => instantiate x (witnessSlot V (f :: Γ) x p) p :: f :: Γ
  | _ => f :: Γ

private theorem addTrue_contains (Γ : List Formula) (f : Formula) :
    ∀ q ∈ f :: Γ, q ∈ addTrue V Γ f := by
  cases f <;> intro q h
  all_goals first | exact h | exact List.mem_cons_of_mem _ h

private theorem addTrue_regular (Γ : List Formula) (f : Formula)
    (hΓ : ∀ q ∈ Γ, Regular V.accepts q) (hf : Regular V.accepts f) :
    ∀ q ∈ addTrue V Γ f, Regular V.accepts q := by
  have hbase (q) (hq : q ∈ f :: Γ) : Regular V.accepts q :=
    (List.mem_cons.mp hq).elim (fun e => e.symm ▸ hf) (hΓ q)
  cases f <;> first | exact hbase | skip
  rename_i x p
  rintro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact regular_witness hf (witnessSlot_spec V _ x p).1
  · exact hbase q hq

private theorem addTrue_consistent (Γ : List Formula) (f : Formula)
    (hΓ : ∀ q ∈ Γ, Regular V.accepts q) (hf : Regular V.accepts f)
    (hc : ContextConsistent Ax (f :: Γ)) : ContextConsistent Ax (addTrue V Γ f) := by
  cases f <;> first | exact hc | skip
  rename_i x p
  have hy := witnessSlot_spec V (.ex x p :: Γ) x p
  have hx : ∀ f ∈ .ex x p :: Γ, ¬ Formula.Free x f := by
    intro f hm hh
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hh.1 rfl
    · exact hf.1 ((scoped_free (hΓ f hm) hh).resolve_right id)
  exact context_witness hc (.hyp (by simp)) hx (Nat.ne_of_lt hy.2.1) hy.2.2.1
    (scoped_not_binds hf.2.2 (Or.inl rfl)) hy.2.2.2.1 hy.2.2.2.2


private noncomputable def add (Γ : List Formula) (f : Formula) : List Formula := by
  classical
  exact if Regular V.accepts f then
    if ContextConsistent Ax (f :: Γ) then addTrue V Γ f else .neg f :: Γ
  else Γ

private theorem add_preserves (Γ : List Formula) (f : Formula) :
    ∀ q ∈ Γ, q ∈ add V Ax Γ f := by
  classical
  intro q h
  unfold add
  split
  · split
    · exact addTrue_contains V Γ f q (List.mem_cons_of_mem _ h)
    · exact List.mem_cons_of_mem _ h
  · exact h

private theorem add_regular (Γ : List Formula) (f : Formula)
    (hΓ : ∀ q ∈ Γ, Regular V.accepts q) : ∀ q ∈ add V Ax Γ f, Regular V.accepts q := by
  classical
  unfold add
  split
  · rename_i hf
    split
    · exact addTrue_regular V Γ f hΓ hf
    · intro q h
      exact (List.mem_cons.mp h).elim (fun e => e.symm ▸ hf) (hΓ q)
  · exact hΓ

private theorem add_consistent (Γ : List Formula) (f : Formula)
    (hΓ : ∀ q ∈ Γ, Regular V.accepts q) (hc : ContextConsistent Ax Γ) :
    ContextConsistent Ax (add V Ax Γ f) := by
  classical
  unfold add
  split
  · rename_i hf
    split
    · rename_i hfcons
      exact addTrue_consistent V Ax Γ f hΓ hf hfcons
    · rename_i hfinc
      exact (context_decision hc f).resolve_left hfinc
  · exact hc

private theorem add_decides (Γ : List Formula) (f : Formula) (hf : Regular V.accepts f) :
    f ∈ add V Ax Γ f ∨ f.neg ∈ add V Ax Γ f := by
  classical
  unfold add
  simp only [if_pos hf]
  split
  · exact Or.inl (addTrue_contains V Γ f f (by simp))
  · exact Or.inr (by simp)

private theorem add_ex_witness (Γ : List Formula) (x : Nat) (p : Formula)
    (hf : Regular V.accepts (.ex x p)) :
    (.neg (.ex x p)) ∈ add V Ax Γ (.ex x p) ∨ ∃ y, V.accepts y ∧ bound p ≤ y ∧
      instantiate x y p ∈ add V Ax Γ (.ex x p) := by
  classical
  unfold add
  simp only [if_pos hf]
  split
  · refine Or.inr ⟨witnessSlot V (.ex x p :: Γ) x p,
      (witnessSlot_spec V _ x p).1,(witnessSlot_spec V _ x p).2.2.1,?_⟩
    exact List.mem_cons_self
  · exact Or.inl (by simp)

private noncomputable def visit (Γ : List Formula) : List Formula → List Formula
  | [] => Γ
  | f :: fs => visit (add V Ax Γ f) fs

private theorem visit_preserves (Γ : List Formula) (fs : List Formula) :
    ∀ q ∈ Γ, q ∈ visit V Ax Γ fs := by
  induction fs generalizing Γ with
  | nil => exact fun _ h => h
  | cons f fs ih =>
    exact fun q h => ih (add V Ax Γ f) q (add_preserves V Ax Γ f q h)

private theorem visit_regular_consistent (Γ : List Formula) (fs : List Formula)
    (hΓ : ∀ q ∈ Γ, Regular V.accepts q) (hc : ContextConsistent Ax Γ) :
    (∀ q ∈ visit V Ax Γ fs, Regular V.accepts q) ∧ ContextConsistent Ax (visit V Ax Γ fs) := by
  induction fs generalizing Γ with
  | nil => exact ⟨hΓ,hc⟩
  | cons f fs ih => exact ih _ (add_regular V Ax Γ f hΓ) (add_consistent V Ax Γ f hΓ hc)

private theorem visit_decides (Γ : List Formula) (fs : List Formula) {f : Formula}
    (hf : f ∈ fs) (hreg : Regular V.accepts f) :
    f ∈ visit V Ax Γ fs ∨ f.neg ∈ visit V Ax Γ fs := by
  induction fs generalizing Γ with
  | nil => simp at hf
  | cons q fs ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · exact (add_decides V Ax Γ f hreg).imp (visit_preserves V Ax _ fs f)
        (visit_preserves V Ax _ fs f.neg)
    · exact ih (add V Ax Γ q) hf

private theorem visit_ex_witness (Γ : List Formula) (fs : List Formula) {x : Nat} {p : Formula}
    (hf : Formula.ex x p ∈ fs) (hreg : Regular V.accepts (.ex x p)) :
    (.neg (.ex x p)) ∈ visit V Ax Γ fs ∨ ∃ y, V.accepts y ∧ bound p ≤ y ∧
      instantiate x y p ∈ visit V Ax Γ fs := by
  induction fs generalizing Γ with
  | nil => simp at hf
  | cons q fs ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · rcases add_ex_witness V Ax Γ x p hreg with h | ⟨y,hy,hyp,hw⟩
      · exact Or.inl (visit_preserves V Ax _ fs _ h)
      · exact Or.inr ⟨y,hy,hyp,visit_preserves V Ax _ fs _ hw⟩
    · exact ih (add V Ax Γ q) hf

noncomputable def stage : Nat → List Formula
  | 0 => []
  | n+1 => visit V Ax (stage n) (formulas n)

theorem stage_mono {n m : Nat} (h : n ≤ m) :
    ∀ q ∈ stage V Ax n, q ∈ stage V Ax m := by
  induction h with
  | refl => exact fun _ h => h
  | @step m h ih => exact fun q hq => visit_preserves V Ax _ _ q (ih q hq)

theorem stage_regular_consistent (initial : SyntacticallyConsistent Ax) (n : Nat) :
    (∀ q ∈ stage V Ax n, Regular V.accepts q) ∧ ContextConsistent Ax (stage V Ax n) := by
  induction n with
  | zero => exact ⟨by simp [stage],initial⟩
  | succ n ih => exact visit_regular_consistent V Ax _ _ ih.1 ih.2

def Positive (p : Formula) : Prop := ∃ n, p ∈ stage V Ax n

private theorem jointly {qs : List Formula} (h : ∀ f ∈ qs, Positive V Ax f) :
    ∃ n, ∀ f ∈ qs, f ∈ stage V Ax n := by
  induction qs with
  | nil => exact ⟨0,by simp⟩
  | cons q qs ih =>
    obtain ⟨n,hn⟩ := h q (by simp)
    obtain ⟨m,hm⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    refine ⟨Nat.max n m,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact stage_mono V Ax (Nat.le_max_left ..) f hn
    · exact stage_mono V Ax (Nat.le_max_right ..) f (hm f hf)

theorem positive_decision {f : Formula} (hf : Regular V.accepts f) :
    Positive V Ax f ∨ Positive V Ax f.neg :=
  (visit_decides V Ax (stage V Ax (bound f)) _ (mem_formulas f _ (Nat.le_refl _)) hf).imp
    (fun h => ⟨bound f + 1,h⟩) (fun h => ⟨bound f + 1,h⟩)

theorem positive_not_both (initial : SyntacticallyConsistent Ax) {p : Formula}
    (h : Positive V Ax p) (hn : Positive V Ax p.neg) : False := by
  obtain ⟨n,hn⟩ := jointly V Ax (qs := [p,p.neg]) (by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact h
    · simp at hf
      exact hf.symm ▸ hn)
  exact (stage_regular_consistent V Ax initial n).2
    (.contradiction (.hyp (hn p (by simp))) (.hyp (hn p.neg (by simp))))

theorem positive_witness (initial : SyntacticallyConsistent Ax) {x : Nat} {p : Formula}
    (he : Positive V Ax (.ex x p)) :
    ∃ y, V.accepts y ∧ bound p ≤ y ∧ Positive V Ax (instantiate x y p) := by
  have hf : Regular V.accepts (.ex x p) := by
    obtain ⟨n,hn⟩ := he
    exact (stage_regular_consistent V Ax initial n).1 _ hn
  let n := bound (.ex x p)
  rcases visit_ex_witness V Ax (stage V Ax n) (formulas n)
    (mem_formulas (.ex x p) n (Nat.le_refl _)) hf with h | ⟨y,hy,hp,hw⟩
  · exact (positive_not_both V Ax initial he ⟨n+1,h⟩).elim
  · exact ⟨y,hy,hp,n+1,hw⟩

/-- One application of deduction to already accepted hypotheses.
All the premises and the denied conclusion are tested in a common
finite context, so arbitrary weakening is unnecessary. -/
theorem positive_of_local (initial : SyntacticallyConsistent Ax) {p : Formula} {qs : List Formula}
    (hreg : Regular V.accepts p) (hps : ∀ f ∈ qs, Positive V Ax f)
    (proof : ∀ Γ : List Formula, (∀ f ∈ qs, f ∈ Γ) → Derives Ax Γ p) :
    Positive V Ax p := by
  rcases positive_decision V Ax hreg with h | h
  · exact h
  obtain ⟨n,hn⟩ := jointly V Ax (qs := p.neg :: qs) (fun f hf =>
    (List.mem_cons.mp hf).elim (fun e => e.symm ▸ h) (hps f))
  have hf := proof _ (fun f hf => hn f (List.mem_cons_of_mem _ hf))
  exact ((stage_regular_consistent V Ax initial n).2
    (.contradiction hf (.hyp (hn p.neg (by simp))))).elim

end Mereology.Paired.Henkin
