import Mereology.PrivateLimitNaming
import Mereology.OperationalNameOrder

namespace Mereology.Paired.PrivateLimit

universe u
variable {D : Type u} {M : Structure D}

def Output (M : Structure D) (k : NameKey D) (x : D) : Prop :=
  M.IsType k.cutoff ∧ M.IsType k.fibre ∧ M.Zero k.root ∧
  M.toLanguageStructure.Below k.fibre k.cutoff ∧ M.toLanguageStructure.Below k.root k.cutoff ∧
  M.Stage k.cutoff x ∧
  match k.operation with
  | .root => k.fibre = k.root ∧ ∀ y, M.TypeFibre k.cutoff k.fibre y ↔ y = x
  | .empty => M.Next k.root k.fibre ∧ ∀ y, M.EmptyFibre k.cutoff k.fibre y ↔ y = x
  | .occupied => M.Next k.root k.fibre ∧ ∀ y, M.NonemptyFibre k.cutoff k.fibre y ↔ y = x
  | .tag => ∀ y, M.PrivateLimitRead k.cutoff k.fibre k.root y ↔ y = x

def quotedOutput (op : NameOperation) :
    {f : Formula // ∀ (D : Type u) (M : Structure D) (v : Nat → D),
      f.realize M v ↔ Output M (NameKey.mk (v 0) (v 2) (v 4) op) (v 6)} := by
  cases op
  · exact NameOperation.quotedOutput .root
  · exact NameOperation.quotedOutput .empty
  · exact NameOperation.quotedOutput .occupied
  · simp only [Output]
    quote_paired_open 4

theorem output_types {k : NameKey D} {x : D} (h : Output M k x) : k.Types M :=
  ⟨h.1,h.2.1,h.2.2.1.1⟩

theorem output_stage {k : NameKey D} {x : D} (h : Output M k x) : M.Stage k.cutoff x :=
  h.2.2.2.2.2.1

theorem output_unique {k : NameKey D} {x y : D}
    (hx : Output M k x) (hy : Output M k y) : x = y := by
  obtain ⟨t,e,z,k⟩ := k
  obtain ⟨_,_,_,_,_,_,hx⟩ := hx
  obtain ⟨_,_,_,_,_,_,hy⟩ := hy
  cases k
  · exact (hy.2 x).mp ((hx.2 x).mpr rfl)
  · exact (hy.2 x).mp ((hx.2 x).mpr rfl)
  · exact (hy.2 x).mp ((hx.2 x).mpr rfl)
  · exact (hy x).mp ((hx x).mpr rfl)

theorem name_iff_output {x : D} : M.PrivateLimitName x ↔ ∃ k : NameKey D, Output M k x := by
  constructor
  · rintro ⟨t,e,z,ht,he,hz,het,hzt,hs,h⟩
    rcases h with h | h | h | h
    · exact ⟨⟨t,e,z,.root⟩,ht,he,hz,het,hzt,hs,h⟩
    · exact ⟨⟨t,e,z,.empty⟩,ht,he,hz,het,hzt,hs,h⟩
    · exact ⟨⟨t,e,z,.occupied⟩,ht,he,hz,het,hzt,hs,h⟩
    · exact ⟨⟨t,e,z,.tag⟩,ht,he,hz,het,hzt,hs,h⟩
  · rintro ⟨⟨t,e,z,k⟩,ht,he,hz,het,hzt,hs,h⟩
    refine ⟨t,e,z,ht,he,hz,het,hzt,hs,?_⟩
    cases k
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))

private def selectedSlot (i : Nat) : Nat := if i = 0 then 8 else 2*i+1

private theorem selectedSlot_injective : Function.Injective selectedSlot := by
  intro a b h
  unfold selectedSlot at h
  split at h <;> split at h <;> omega

private def selectedKeys (f : Formula) (v : Nat → D) : KeyFormula D where
  code op := .ex 6 (.ex 8 (.conj ((quotedOutput.{u} op).val)
    (.conj (.labels 8 6) (f.reindex selectedSlot))))
  params j := v (j / 2)

private theorem selectedKeys_correct (f : Formula) (v : Nat → D) (k : NameKey D) :
    (selectedKeys f v).accepts M k ↔
      ∃ x a, Output M k x ∧ M.labels a x ∧ f.realize M (assign v 0 a) := by
  let p := assign (assign (assign (selectedKeys f v).params 0 k.cutoff) 2 k.fibre) 4 k.root
  change (∃ x a, ((quotedOutput k.operation).val).realize M (assign (assign p 6 x) 8 a) ∧
    M.labels a x ∧ (f.reindex selectedSlot).realize M (assign (assign p 6 x) 8 a)) ↔ _
  have hOut (x a : D) :
      (quotedOutput k.operation).val.realize M (assign (assign p 6 x) 8 a) ↔ Output M k x := by
    rw [(quotedOutput k.operation).property]
    simp [p, assign]
  have hEval (x a : D) :
      (f.reindex selectedSlot).realize M (assign (assign p 6 x) 8 a) ↔ f.realize M (assign v 0 a) := by
    rw [Formula.reindex_correct M _ selectedSlot_injective]
    have he : assign (assign p 6 x) 8 a ∘ selectedSlot = assign v 0 a := by
      funext i
      by_cases hi : i = 0
      · simp [selectedSlot,hi]
      · simp only [Function.comp_apply,selectedSlot,hi,if_false]
        rw [assign_other _ _ _ _ (by omega),assign_other _ _ _ _ (by omega)]
        unfold p
        rw [assign_other _ _ _ _ (by omega),assign_other _ _ _ _ (by omega),
          assign_other _ _ _ _ (by omega),assign_other _ _ _ _ hi]
        change v ((2*i+1)/2) = v i
        congr 1
        omega
    rw [he]
  exact exists_congr (fun x => exists_congr fun a =>
    and_congr (hOut x a) (and_congr Iff.rfl (hEval x a)))

/-- Among any nonempty definable collection of labels, the operational
names have a least key. The key determines a unique label. -/
theorem least_selected_label (T : PrivateLimitTheory M) (f : Formula) (v : Nat → D)
    (h : ∃ a x, M.labels a x ∧ f.realize M (assign v 0 a)) :
    ∃ (k : NameKey D) (a x : D), Output M k x ∧ M.labels a x ∧ f.realize M (assign v 0 a) ∧
      ∀ (j : NameKey D) b y, Output M j y → M.labels b y → f.realize M (assign v 0 b) →
        (j = k ∧ b = a) ∨ k.Lt M j := by
  obtain ⟨k,hk,hmin⟩ := T.toBaseTheory.least_key (selectedKeys f v)
    (fun k hk => by
      obtain ⟨x,a,hx,_,_⟩ := (selectedKeys_correct f v k).mp hk
      exact output_types hx)
    (by obtain ⟨a,x,hax,hf⟩ := h
        obtain ⟨k,hk⟩ := name_iff_output.mp (T.naming x ⟨a,hax⟩)
        exact ⟨k,(selectedKeys_correct f v k).mpr ⟨x,a,hk,hax,hf⟩⟩)
  obtain ⟨x,a,hx,ha,hf⟩ := (selectedKeys_correct f v k).mp hk
  refine ⟨k,a,x,hx,ha,hf,?_⟩
  intro j b y hy hb hfb
  rcases hmin j ((selectedKeys_correct f v j).mpr ⟨y,b,hy,hb,hfb⟩) with rfl | h
  · exact .inl ⟨rfl,(T.labelIdentity hb ha).mpr (output_unique hy hx)⟩
  · exact .inr h

end Mereology.Paired.PrivateLimit

namespace Mereology.Paired.BaseTheory

universe u
variable {D : Type u} {M : Structure D}

/-- The unbounded reading and the stage reading agree once the cutoff
is above the carrier and the root. -/
theorem privateLimitRead_iff {t e z Y : D} (T : BaseTheory M)
    (he : M.IsType e) (hz : M.IsType z)
    (het : M.toLanguageStructure.Below e t) (hzt : M.toLanguageStructure.Below z t) :
    M.PrivateLimitRead t e z Y ↔ M.toLanguageStructure.Limit e ∧
      ∃ C Z, M.toLanguageStructure.HasType C e ∧ M.toLanguageStructure.HasType Z z ∧
        Z ≠ Y ∧ M.toLanguageStructure.Member Z C ∧ M.toLanguageStructure.Member Y C ∧
        ∀ W, M.toLanguageStructure.Member W C → W = Z ∨ W = Y := by
  constructor
  · rintro ⟨hl,_,C,Z,hC,hZ,hne,hmZ,hmY,hext⟩
    exact ⟨hl,C,Z,hC.2.2,hZ.2.2,hne,hmZ,hmY,hext⟩
  · rintro ⟨hl,C,Z,hC,hZ,hne,hmZ,hmY,hext⟩
    have hTypeStage (a : D) (ha : M.IsType a) (hat : M.toLanguageStructure.Below a t) :
        M.Stage t a := BaseTheory.stage_of_atom ((T.stageAtom_type ha).mpr hat)
    have hSC := (T.stage_set_iff hC).mpr het
    obtain ⟨l,hlY,hlC⟩ := hmY
    have hsY := T.stage_set_of_label hlY (T.stage_part hSC hlC)
    exact ⟨hl,hsY,C,Z,⟨hTypeStage e he het,hSC,hC⟩,
      ⟨hTypeStage z hz hzt,(T.stage_set_iff hZ).mpr hzt,hZ⟩,hne,hmZ,⟨l,hlY,hlC⟩,hext⟩

end Mereology.Paired.BaseTheory
