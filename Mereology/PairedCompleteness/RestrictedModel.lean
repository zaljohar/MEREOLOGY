import Mereology.PairedCompleteness.Henkin

namespace Mereology.Paired.Henkin

/-- A complete named diagram on a fragment whose closed instances use
only the reserved parameters. The closure assumptions give exactly the
instances needed by the truth lemma. -/
structure RestrictedSaturated (P : Formula → Prop) (Param : Nat → Prop)
    (Good : Formula → Prop) : Prop where
  inhabited : ∃ n, Param n
  good_equal : ∀ {x y}, Good (.equal x y) → Param x ∧ Param y
  good_part : ∀ {x y}, Good (.part x y) → Param x ∧ Param y
  good_labels : ∀ {x y}, Good (.labels x y) → Param x ∧ Param y
  good_pair : ∀ {x y z}, Good (.pair x y z) → Param x ∧ Param y ∧ Param z
  good_neg : ∀ {p}, Good (.neg p) → Good p
  good_conj : ∀ {p q}, Good (.conj p q) → Good p ∧ Good q
  good_instantiate : ∀ {x y p}, Good (.ex x p) → Param y → bound p ≤ y →
    Good (instantiate x y p)
  eq_refl : ∀ x, Param x → P (.equal x x)
  eq_symm : ∀ {x y}, Param x → Param y → P (.equal x y) → P (.equal y x)
  eq_trans : ∀ {x y z}, Param x → Param y → Param z →
    P (.equal x y) → P (.equal y z) → P (.equal x z)
  part_congr : ∀ {a b c d}, Param a → Param b → Param c → Param d →
    P (.equal a b) → P (.equal c d) → (P (.part a c) ↔ P (.part b d))
  labels_congr : ∀ {a b c d}, Param a → Param b → Param c → Param d →
    P (.equal a b) → P (.equal c d) → (P (.labels a c) ↔ P (.labels b d))
  pair_congr : ∀ {a b c d e f}, Param a → Param b → Param c → Param d → Param e → Param f →
    P (.equal a b) → P (.equal c d) → P (.equal e f) →
    (P (.pair a c e) ↔ P (.pair b d f))
  neg_iff : ∀ {p}, Good (.neg p) → (P (.neg p) ↔ ¬ P p)
  conj_iff : ∀ {p q}, Good (.conj p q) → (P (.conj p q) ↔ P p ∧ P q)
  witness : ∀ {x p}, Good (.ex x p) → P (.ex x p) →
    ∃ y q, Param y ∧ Good q ∧ Formula.Substitution x y p q ∧ P q
  exists_intro : ∀ {x y p q}, Good (.ex x p) → Param y → Good q →
    Formula.Substitution x y p q → P q → P (.ex x p)
  fresh_alias : ∀ y, Param y → ∀ n, ∃ z, Param z ∧ n ≤ z ∧ P (.equal y z)

namespace RestrictedSaturated

variable {P : Formula → Prop} {Param : Nat → Prop} {Good : Formula → Prop}
variable (H : RestrictedSaturated P Param Good)

def nameSetoid : Setoid {x // Param x} where
  r x y := P (.equal x.val y.val)
  iseqv :=
    ⟨fun x => H.eq_refl x.val x.property,
      fun {x y} => H.eq_symm x.property y.property,
      fun {x y z} => H.eq_trans x.property y.property z.property⟩

abbrev Names := Quotient H.nameSetoid

def ofParam (x : {x // Param x}) : H.Names := Quotient.mk H.nameSetoid x

noncomputable def named (x : Nat) : H.Names := by
  classical
  exact if h : Param x then H.ofParam ⟨x,h⟩
    else H.ofParam ⟨H.inhabited.choose,H.inhabited.choose_spec⟩

theorem named_param {x : Nat} (hx : Param x) : H.named x = H.ofParam ⟨x,hx⟩ := by
  simp [named,hx]

theorem named_eq {x y : Nat} (hx : Param x) (hy : Param y) :
    H.named x = H.named y ↔ P (.equal x y) := by
  rw [H.named_param hx,H.named_param hy]
  exact ⟨Quotient.exact,fun h => Quotient.sound (s := H.nameSetoid) h⟩

private def bin (R : {x // Param x} → {x // Param x} → Prop)
    (hc : ∀ {a b c d : {x // Param x}}, P (.equal a.val b.val) → P (.equal c.val d.val) →
      (R a c ↔ R b d)) (x y : H.Names) : Prop :=
  Quotient.liftOn₂ x y R (fun _ _ _ _ e f => propext (hc e f))

private def tern (R : {x // Param x} → {x // Param x} → {x // Param x} → Prop)
    (hc : ∀ {a b c d e f : {x // Param x}}, P (.equal a.val b.val) → P (.equal c.val d.val) →
      P (.equal e.val f.val) → (R a c e ↔ R b d f)) (x y z : H.Names) : Prop :=
  Quotient.liftOn z (fun c =>
    H.bin (fun a b => R a b c) (fun e f => hc e f (H.eq_refl c.val c.property)) x y) (by
      intro c d h
      induction x using Quotient.inductionOn with
      | h a =>
        induction y using Quotient.inductionOn with
        | h b =>
          exact propext (hc (H.eq_refl a.val a.property) (H.eq_refl b.val b.property) h))

def model : Structure H.Names where
  part := H.bin (fun a b => P (.part a.val b.val))
    (fun {a b c d} => H.part_congr a.property b.property c.property d.property)
  labels := H.bin (fun a b => P (.labels a.val b.val))
    (fun {a b c d} => H.labels_congr a.property b.property c.property d.property)
  pair := H.tern (fun a b c => P (.pair a.val b.val c.val))
    (fun {a b c d e f} => H.pair_congr a.property b.property c.property d.property e.property f.property)

theorem truth (p : Formula) (hg : Good p) : p.realize H.model H.named ↔ P p := by
  suffices goal : ∀ n (p : Formula), depth p = n → Good p →
      (p.realize H.model H.named ↔ P p) from
    goal (depth p) p rfl hg
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro p hd hp
    cases p with
    | equal x y => exact H.named_eq (H.good_equal hp).1 (H.good_equal hp).2
    | part x y =>
      change H.model.part (H.named x) (H.named y) ↔ _
      rw [H.named_param (H.good_part hp).1,H.named_param (H.good_part hp).2]
      rfl
    | labels x y =>
      change H.model.labels (H.named x) (H.named y) ↔ _
      rw [H.named_param (H.good_labels hp).1,H.named_param (H.good_labels hp).2]
      rfl
    | pair x y z =>
      change H.model.pair (H.named x) (H.named y) (H.named z) ↔ _
      obtain ⟨hx,hy,hz⟩ := H.good_pair hp
      rw [H.named_param hx,H.named_param hy,H.named_param hz]
      rfl
    | neg p =>
      exact (not_congr (ih (depth p) (by simp [depth] at hd; omega) p rfl (H.good_neg hp))).trans
        (H.neg_iff hp).symm
    | conj p q =>
      have ⟨hg₁,hg₂⟩ := H.good_conj hp
      exact (and_congr (ih (depth p) (hd ▸ Nat.lt_succ_of_le (Nat.le_max_left ..)) p rfl hg₁)
        (ih (depth q) (hd ▸ Nat.lt_succ_of_le (Nat.le_max_right ..)) q rfl hg₂)).trans (H.conj_iff hp).symm
    | ex x p =>
      have inst (y : Nat) (q : Formula) (h : Formula.Substitution x y p q) (hq : Good q) :
          p.realize H.model (assign H.named x (H.named y)) ↔ P q :=
        (h.realize_iff H.model H.named).symm.trans
          (ih (depth q) (by rw [depth_of_substitution h]; simp [depth] at hd; omega) q rfl hq)
      constructor
      · rintro ⟨a,ha⟩
        induction a using Quotient.inductionOn with
        | h y =>
          change p.realize H.model (assign H.named x (H.ofParam y)) at ha
          rw [← H.named_param y.property] at ha
          obtain ⟨z,hz,hb,hyz⟩ := H.fresh_alias y.val y.property (bound p)
          rw [H.named_eq y.property hz |>.mpr hyz] at ha
          have hs := instantiate_substitution x z p hb
          have hg' := H.good_instantiate hp hz hb
          exact H.exists_intro hp hz hg' hs ((inst z (instantiate x z p) hs hg').mp ha)
      · intro hex
        obtain ⟨y,q,_,hq,hs,hq'⟩ := H.witness hp hex
        exact ⟨H.named y,(inst y q hs hq).mpr hq'⟩

theorem realizes_closed_axioms {Ax : Formula → Prop}
    (closed : ∀ p, Ax p → ∀ i, ¬ p.Free i)
    (included : ∀ p, Ax p → Good p ∧ P p) :
    ∀ p, Ax p → ∀ v : Nat → H.Names, p.realize H.model v := by
  intro p hp v
  exact (p.realize_congr H.model H.named v (fun i hi => (closed p hp i hi).elim)).mp
    ((H.truth p (included p hp).1).mpr (included p hp).2)

end RestrictedSaturated
end Mereology.Paired.Henkin
