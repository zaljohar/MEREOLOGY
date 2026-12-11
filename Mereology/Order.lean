import Mereology.Foundation

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure

variable (M : LanguageStructure D)

def First (a : D) : Prop :=
  M.Empty a ∧ ∀ b, M.Empty b → b ≠ a → M.Below a b

def Next (a b : D) : Prop :=
  M.Below a b ∧ ∀ c, M.Below a c → c ≠ b → M.Below b c

def LeastLimit (l : D) : Prop :=
  M.Limit l ∧ ∀ d, M.Limit d → d ≠ l → M.Below l d

def LastLimit (l : D) : Prop :=
  M.Limit l ∧ ∀ d, M.Limit d → d ≠ l → M.Below d l

end LanguageStructure

namespace Core
variable (T : Core M)
include T

omit T in
theorem below_irrefl (a : D) : ¬ M.Below a a := fun h => h.2 rfl

omit T in
theorem below_of_reach_ne {a b : D} : M.Reach a b → a ≠ b → M.Below a b :=
  And.intro

theorem first_exists : ∃ a, M.First a := by
  obtain ⟨e, he⟩ := T.infinity
  letI : Nonempty D := ⟨e⟩
  have hd : Definable₁ M (fun a => M.Empty a) := by first_order
  obtain ⟨a, ha, _⟩ := T.least_of_definable _ hd (Exists.intro e he.1) (fun _ h => h)
  exact ⟨a, ha⟩

theorem first_no_below {a : D} (ha : M.First a) {b : D} : ¬ M.Below b a :=
  fun h => T.below_asymm h (ha.2 b h.1.1 h.2)

theorem next_exists {a : D} (ha : M.Empty a) : ∃ b, M.Next a b := by
  have hd : Definable₁ M (fun b => M.Below a b) := by first_order
  obtain ⟨b, hb, _⟩ := T.least_of_definable _ hd (T.marker_above ha) (fun _ h => h.1.2.1)
  exact ⟨b, hb⟩

theorem next_no_between {a b c : D} (h : M.Next a b) (hac : M.Below a c) :
    ¬ M.Below c b := fun hcb => T.below_asymm hcb (h.2 c hac hcb.2)

theorem next_of_no_between {a b : D} (hab : M.Below a b)
    (h : ∀ c, M.Below a c → ¬ M.Below c b) : M.Next a b := by
  refine ⟨hab, ?_⟩
  intro c hac hne
  rcases T.below_trichotomy hab.1.2.1 hac.1.2.1 with hbc | e | hcb
  · exact hbc
  · exact (hne e.symm).elim
  · exact (h c hac hcb).elim

theorem least_limit_exists : ∃ l, M.LeastLimit l := by
  obtain ⟨e, he⟩ := T.infinity
  letI : Nonempty D := ⟨e⟩
  have hd : Definable₁ M (fun l => M.Limit l) := by first_order
  obtain ⟨l, hl, _⟩ := T.least_of_definable _ hd (Exists.intro e he) (fun _ h => h.1)
  exact ⟨l, hl⟩

theorem next_below_limit {a l b : D} (hl : M.Limit l)
    (hal : M.Below a l) (hn : M.Next a b) : M.Below b l := by
  obtain ⟨c, hac, hcl⟩ := hl.2.2 a hal
  by_cases h : c = b
  · exact h ▸ hcl
  · exact T.below_trans (hn.2 c hac h) hcl

theorem next_unique {a b c : D} (hab : M.Next a b) (hac : M.Next a c) : b = c := by
  apply Classical.byContradiction
  intro h
  exact T.below_asymm (hab.2 c hac.1 (Ne.symm h)) (hac.2 b hab.1 h)

theorem predecessor_of_not_limit {b a : D} (hab : M.Below a b)
    (h : ¬ M.Limit b) : ∃ c, M.Next c b := by
  classical
  apply Classical.byContradiction
  intro hnone
  apply h
  refine ⟨hab.1.2.1, ⟨a, hab⟩, ?_⟩
  intro c hcb
  obtain ⟨d, hd⟩ := T.next_exists hcb.1.1
  by_cases e : b = d
  · exact (hnone ⟨c, e.symm ▸ hd⟩).elim
  · rcases T.below_trichotomy hd.1.1.2.1 hcb.1.2.1 with hdb | he | hbd
    · exact ⟨d, hd.1, hdb⟩
    · exact (e he.symm).elim
    · exact (T.next_no_between hd hcb hbd).elim

theorem first_below_limit {a l : D} (ha : M.First a) (hl : M.Limit l) : M.Below a l := by
  obtain ⟨b, hb⟩ := hl.2.1
  apply ha.2 l hl.1
  intro h
  exact T.first_no_below ha (h ▸ hb)

theorem initial_induction {z l : D} (hz : M.First z) (hl : M.LeastLimit l)
    (p : D → Prop) (hd : Definable₁ M (fun a => M.Below a l ∧ ¬ p a))
    (hzero : p z)
    (hs : ∀ a b, M.Next a b → M.Below b l → p a → p b) :
    ∀ a, M.Below a l → p a := by
  intro a ha
  apply Classical.byContradiction
  intro hn
  obtain ⟨b, hb, _⟩ := T.least_of_definable _ hd (Exists.intro a ⟨ha, hn⟩)
    (fun _ h => h.1.1.1)
  have hne : b ≠ z := fun e => hb.1.2 (e.symm ▸ hzero)
  have hzb := hz.2 b hb.1.1.1.1 hne
  have hbnot : ¬ M.Limit b := fun h => T.below_asymm hb.1.1 (hl.2 b h hb.1.1.2)
  obtain ⟨c, hc⟩ := T.predecessor_of_not_limit hzb hbnot
  have hpc : p c := by
    apply Classical.byContradiction
    intro hnc
    exact T.below_asymm hc.1
      (hb.2 c ⟨T.below_trans hc.1 hb.1.1, hnc⟩ hc.1.2)
  exact hb.1.2 (hs c b hc hb.1.1 hpc)

theorem supremum_limit (p : D → Prop)
    (hDef : Definable₁ M (fun b => M.Empty b ∧ ∀ a, p a → M.Below a b))
    (hnonempty : ∃ a, p a)
    (hunboundedInP : ∀ a, p a → ∃ b, p b ∧ M.Below a b)
    (hbound : ∃ b, M.Empty b ∧ ∀ a, p a → M.Below a b) :
    ∃ l, M.Limit l ∧ (∀ a, p a → M.Below a l) ∧
      ∀ b, M.Below b l → ∃ a, p a ∧ M.Below b a := by
  obtain ⟨l, hl, _⟩ := T.least_of_definable _ hDef hbound (fun _ h => h.1)
  have hc : ∀ b, M.Below b l → ∃ a, p a ∧ M.Below b a := by
    intro b hb
    apply Classical.byContradiction
    intro h
    have hupper : ∀ a, p a → M.Below a b := by
      intro a ha
      have hea := (hl.1.2 a ha).1.1
      rcases T.below_trichotomy hea hb.1.1 with hab | heq | hba
      · exact hab
      · obtain ⟨c, hc, hac⟩ := hunboundedInP a ha
        exact (h ⟨c, hc, heq ▸ hac⟩).elim
      · exact (h ⟨a, ha, hba⟩).elim
    exact T.below_asymm hb (hl.2 b ⟨hb.1.1, hupper⟩ hb.2)
  obtain ⟨a, ha⟩ := hnonempty
  exact ⟨l, ⟨hl.1.1, ⟨a, hl.1.2 a ha⟩, fun b hb =>
    let ⟨c, hcp, hbc⟩ := hc b hb
    ⟨c, hbc, hl.1.2 c hcp⟩⟩, hl.1.2, hc⟩

theorem limits_cofinal_or_last :
    (∀ a, M.Empty a → ∃ l, M.Limit l ∧ M.Below a l) ∨ ∃ l, M.LastLimit l := by
  classical
  by_cases hcof : ∀ a, M.Empty a → ∃ l, M.Limit l ∧ M.Below a l
  · exact Or.inl hcof
  · right
    apply Classical.byContradiction
    intro hnolast
    have hmore (a : D) (ha : M.Limit a) : ∃ b, M.Limit b ∧ M.Below a b := by
      apply Classical.byContradiction
      intro hnone
      apply hnolast
      refine ⟨a, ha, ?_⟩
      intro b hb hne
      rcases T.below_trichotomy hb.1 ha.1 with hba | e | hab
      · exact hba
      · exact (hne e).elim
      · exact (hnone ⟨b, hb, hab⟩).elim
    have hbound : ∃ b, M.Empty b ∧ ∀ a, M.Limit a → M.Below a b := by
      have hmissing : ∃ a, M.Empty a ∧ ¬ ∃ l, M.Limit l ∧ M.Below a l := by
        apply Classical.byContradiction
        intro hn
        apply hcof
        intro a ha
        exact Classical.byContradiction fun h => hn ⟨a, ha, h⟩
      obtain ⟨a, ha, hnone⟩ := hmissing
      obtain ⟨b, hab⟩ := T.marker_above ha
      refine ⟨b, hab.1.2.1, ?_⟩
      intro l hl
      rcases T.below_trichotomy hl.1 ha with hla | e | hal
      · exact T.below_trans hla hab
      · exact e.symm ▸ hab
      · exact (hnone ⟨l, hl, hal⟩).elim
    obtain ⟨a, ha⟩ := T.infinity
    haveI : Nonempty D := ⟨a⟩
    have hd : Definable₁ M (fun b => M.Empty b ∧ ∀ a, M.Limit a → M.Below a b) := by
      first_order
    obtain ⟨l, hl, hb, _⟩ := T.supremum_limit _ hd T.infinity hmore hbound
    exact (hb l hl).2 rfl

end Core
end Mereology
