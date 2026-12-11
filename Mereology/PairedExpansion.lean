import Mereology.PairedTranslation
import Mereology.Relations

namespace Mereology.Paired.Expansion

universe u
open LanguageStructure
variable {D : Type u} {M : LanguageStructure D}

def Seed (d q : D) : Prop := ∃ a, M.Atom a ∧ M.PairName d a q

def Closed (d R : D) : Prop :=
  (∀ q, Seed (M := M) d q → M.AtomicPart q R) ∧
  ∀ a b q, M.AtomicPart a R → M.AtomicPart b R → M.PairName a b q → M.AtomicPart q R

def Token (d q : D) : Prop :=
  M.Atom q ∧ ∀ R, Closed (M := M) d R → M.AtomicPart q R

def Valid (d X : D) : Prop := ∀ q, M.AtomicPart q X → Token (M := M) d q

abbrev Domain (d : D) := { X : D // Valid (M := M) d X }

/-- An aggregate image under the copy map a ↦ PairName d a. -/
def Copy (d X Y : D) : Prop :=
  ∀ q, M.AtomicPart q Y ↔ ∃ a, M.AtomicPart a X ∧ M.PairName d a q

def model (d : D) : Structure (Domain (M := M) d) where
  part X Y := M.part X.val Y.val
  labels a Y := ∃ b X, M.labels b X ∧ M.PairName d b a.val ∧ Copy (M := M) d X Y.val
  pair a b q := M.PairName a.val b.val q.val

def LabelImage (d a Y : D) : Prop :=
  ∃ b X, M.labels b X ∧ M.PairName d b a ∧ Copy (M := M) d X Y

set_option maxHeartbeats 3000000 in
def translation (d : D) : Translation M (model (M := M) d) := by
  let F : Defined M 1 (fun v => Valid (M := M) d (v 0)) := by open_formula
  let G : Defined M 2 (fun v => LabelImage (M := M) d (v 0) (v 1)) := by open_formula
  let H : Defined M 3 (fun v => M.PairName (v 0) (v 1) (v 2)) := by open_formula
  refine ⟨F, G.formula, ?_, H.formula, ?_, fun _ _ => Iff.rfl⟩
  · intro a b
    exact G.correct _
  · intro a b c
    exact H.correct _

end Mereology.Paired.Expansion

namespace Mereology.Core
open LanguageStructure Paired.Expansion

universe u
variable {D : Type u} {M : LanguageStructure D} (T : Core M)
include T

theorem seed_token {d q : D} (hq : Seed (M := M) d q) : Token (M := M) d q := by
  obtain ⟨a, ha, h⟩ := hq
  exact ⟨T.pair_name_atom h, fun R hR => hR.1 q ⟨a, ha, h⟩⟩

theorem token_label {d q : D} (hd : M.Empty d) (hq : Token (M := M) d q) :
    ∃ X, M.labels q X := by
  letI : Nonempty D := ⟨d⟩
  have hdbl : Definable₁ M (fun a => ∃ X, M.labels a X) := by first_order
  obtain ⟨p, hp, -⟩ := T.pair_name_exists hd.1 hd.1
  obtain ⟨R, hR⟩ := T.atomicComprehension _ hdbl ⟨p, T.pair_name_atom hp, Core.pair_name_label hp⟩
  have hclosed : Closed (M := M) d R := by
    refine ⟨?_, ?_⟩
    · rintro q ⟨a, ha, h⟩
      exact (hR q).mpr ⟨T.pair_name_atom h, Core.pair_name_label h⟩
    · intro a b q _ _ h
      exact (hR q).mpr ⟨T.pair_name_atom h, Core.pair_name_label h⟩
  exact ((hR q).mp (hq.2 R hclosed)).2

theorem pairing_token {d a b q : D} (ha : Token (M := M) d a) (hb : Token (M := M) d b)
    (hq : M.PairName a b q) : Token (M := M) d q :=
  ⟨T.pair_name_atom hq, fun R hR => hR.2 a b q (ha.2 R hR) (hb.2 R hR) hq⟩

theorem token_cases {d q : D} (hd : M.Empty d) (hq : Token (M := M) d q) :
    Seed (M := M) d q ∨ ∃ a b, Token (M := M) d a ∧ Token (M := M) d b ∧ M.PairName a b q := by
  let P := fun q => Seed (M := M) d q ∨
    ∃ a b, Token (M := M) d a ∧ Token (M := M) d b ∧ M.PairName a b q
  have hP : Definable₁ M P := by first_order
  obtain ⟨p, hp, -⟩ := T.pair_name_exists hd.1 hd.1
  obtain ⟨R, hR⟩ := T.atomicComprehension _ hP ⟨p, T.pair_name_atom hp, Or.inl ⟨d, hd.1, hp⟩⟩
  have htoken (r : D) (hr : M.AtomicPart r R) : Token (M := M) d r := by
    rcases ((hR r).mp hr).2 with hs | ⟨a, b, ha, hb, h⟩
    · exact T.seed_token hs
    · exact T.pairing_token ha hb h
  have hclosed : Closed (M := M) d R :=
    ⟨fun r h => (hR r).mpr ⟨(T.seed_token h).1, Or.inl h⟩,
     fun a b r ha hb h => (hR r).mpr
      ⟨T.pair_name_atom h, Or.inr ⟨a, b, htoken a ha, htoken b hb, h⟩⟩⟩
  exact ((hR q).mp (hq.2 R hclosed)).2

theorem seed_ne_pair {d a b q : D} (hd : M.Empty d) (ha : Token (M := M) d a)
    (h : M.PairName a b q) : ¬ Seed (M := M) d q := by
  rintro ⟨x, _, hx⟩
  exact hd.2 ((T.pair_name_injective hx h).1.symm ▸ T.token_label hd ha)

theorem down_valid {d X Y : D} (hY : Valid (M := M) d Y) (h : M.part X Y) :
    Valid (M := M) d X :=
  fun _ ha => hY _ ⟨ha.1, T.partTrans ha.2 h⟩

omit T in
theorem token_valid {d a : D} (ha : Token (M := M) d a) : Valid (M := M) d a :=
  fun _ h => (ha.1 _ h.2).symm ▸ ha

theorem atom_iff {d : D} {a : Domain (M := M) d} :
    (model d).toLanguageStructure.Atom a ↔ M.Atom a.val := by
  constructor
  · intro h x hx
    exact congrArg Subtype.val (h ⟨x, T.down_valid a.property hx⟩ hx)
  · intro h x hx
    exact Subtype.ext (h x.val hx)

theorem copy_exists {d X : D} (hd : M.Empty d) :
    ∃ Y : Domain (M := M) d, Copy (M := M) d X Y.val := by
  let P := fun q => ∃ a, M.AtomicPart a X ∧ M.PairName d a q
  have hP : Definable₁ M P := by first_order
  obtain ⟨a, ha⟩ := T.atomicity X
  obtain ⟨q, hq, -⟩ := T.pair_name_exists hd.1 ha.1
  obtain ⟨Y, hY⟩ := T.atomicComprehension _ hP ⟨q, T.pair_name_atom hq, a, ha, hq⟩
  have hc (r : D) : M.AtomicPart r Y ↔ P r :=
    (hY r).trans ⟨And.right, fun h => ⟨T.pair_name_atom h.choose_spec.2, h⟩⟩
  refine ⟨⟨Y, ?_⟩, hc⟩
  intro r hr
  obtain ⟨b, hb, h⟩ := (hc r).mp hr
  exact T.seed_token ⟨b, hb.1, h⟩

theorem copy_functional {d X Y Z : D} (hY : Copy (M := M) d X Y)
    (hZ : Copy (M := M) d X Z) : Y = Z :=
  T.extensionality fun a => (hY a).trans (hZ a).symm

theorem copy_part {d X X' Y Y' : D} (hd : M.Empty d)
    (hY : Copy (M := M) d X Y) (hY' : Copy (M := M) d X' Y') :
    M.part Y Y' ↔ M.part X X' := by
  simp only [T.part_iff_atomicParts (x := Y) (y := Y'), T.part_iff_atomicParts (x := X) (y := X')]
  constructor
  · intro h a ha
    obtain ⟨q, hq, -⟩ := T.pair_name_exists hd.1 ha.1
    obtain ⟨b, hb, h⟩ := (hY' q).mp (h q ((hY q).mpr ⟨a, ha, hq⟩))
    exact (T.pair_name_injective h hq).2 ▸ hb
  · intro h q hq
    obtain ⟨a, ha, hp⟩ := (hY q).mp hq
    exact (hY' q).mpr ⟨a, h a ha, hp⟩


theorem pair_coordinates {a b q : D} (h : M.PairName a b q) : M.Atom a ∧ M.Atom b := by
  have atomOfBelow (x l : D) (hx : M.AtomBelow x l) : M.Atom x := by
    rcases hx with ⟨_, (⟨he, _⟩ | ⟨_, hl, _⟩), _⟩
    · exact he.1
    · exact T.labelAtomic hl
  obtain ⟨l, _, _, _, _, _, hl, _, _, _⟩ := h
  exact ⟨atomOfBelow _ l hl.2.1, atomOfBelow _ l hl.2.2.1⟩

theorem pair_functional {d : D} {a b p q : Domain (M := M) d}
    (hp : (model d).pair a b p) (hq : (model d).pair a b q) : p = q := by
  have ⟨ha, hb⟩ := T.pair_coordinates hp
  obtain ⟨r, _, hu⟩ := T.pair_name_exists ha hb
  exact Subtype.ext ((hu p.val hp).trans (hu q.val hq).symm)

theorem pair_identity {d : D} {a b c e p q : Domain (M := M) d}
    (hp : (model d).pair a b p) (hq : (model d).pair c e q) :
    p = q ↔ a = c ∧ b = e := by
  constructor
  · rintro rfl
    obtain ⟨h₁, h₂⟩ := T.pair_name_injective hp hq
    exact ⟨Subtype.ext h₁, Subtype.ext h₂⟩
  · rintro ⟨rfl, rfl⟩
    exact T.pair_functional hp hq

theorem pair_atomicity {d : D} {a b p : Domain (M := M) d}
    (hp : (model d).pair a b p) :
    (model d).toLanguageStructure.Atom a ∧ (model d).toLanguageStructure.Atom b ∧
      (model d).toLanguageStructure.Atom p :=
  ⟨T.atom_iff.mpr (T.pair_coordinates hp).1, T.atom_iff.mpr (T.pair_coordinates hp).2,
    T.atom_iff.mpr (T.pair_name_atom hp)⟩

theorem pair_totality {d : D} {a b : Domain (M := M) d}
    (ha : (model d).toLanguageStructure.Atom a) (hb : (model d).toLanguageStructure.Atom b) :
    ∃ q, (model d).pair a b q := by
  have ha' := T.atom_iff.mp ha
  have hb' := T.atom_iff.mp hb
  obtain ⟨q, hq, _⟩ := T.pair_name_exists ha' hb'
  have htoken := T.pairing_token (a.property _ (T.atomicPart_self ha'))
    (b.property _ (T.atomicPart_self hb')) hq
  exact ⟨⟨q, token_valid htoken⟩, hq⟩

theorem labeled_seed_parts {d : D} {Y a : Domain (M := M) d}
    (hY : (model d).toLanguageStructure.Labeled Y)
    (ha : (model d).toLanguageStructure.AtomicPart a Y) : Seed (M := M) d a.val := by
  obtain ⟨_, _, _, _, _, hc⟩ := hY
  obtain ⟨b, hb, hp⟩ := (hc a.val).mp ⟨T.atom_iff.mp ha.1, ha.2⟩
  exact ⟨b, hb.1, hp⟩

theorem pair_excluded {d : D} (hd : M.Empty d) {a b p : Domain (M := M) d}
    (hp : (model d).pair a b p) : ¬ (model d).InSet p := by
  rintro ⟨Y, hy, hpart⟩
  have hat := (T.pair_atomicity hp).2.2
  exact T.seed_ne_pair hd (a.property _ (T.atomicPart_self (T.pair_coordinates hp).1)) hp
    (T.labeled_seed_parts hy ⟨hat, hpart⟩)

theorem paired_restriction {d : D} (hd : M.Empty d) {q : Domain (M := M) d}
    (he : (model d).toLanguageStructure.Empty q) :
    (model d).InSet q ∨ ∃ a b, (model d).pair a b q := by
  have hat := T.atom_iff.mp he.1
  rcases T.token_cases hd (q.property _ (T.atomicPart_self hat)) with ⟨a, ha, hq⟩ |
    ⟨a, b, ha, hb, hp⟩
  · have hempty : M.Empty a := by
      refine ⟨ha, ?_⟩
      rintro ⟨X, hx⟩
      obtain ⟨Y, hY⟩ := T.copy_exists (X := X) hd
      exact he.2 ⟨Y, a, X, hx, hq, hY⟩
    obtain ⟨X, hX⟩ := T.restriction a hempty
    obtain ⟨Y, hY⟩ := T.copy_exists (X := X) hd
    obtain ⟨b, hb⟩ := hX.1
    obtain ⟨p, hp, _⟩ := T.pair_name_exists hd.1 (T.labelAtomic hb)
    refine Or.inl ⟨Y, ⟨⟨p, token_valid (T.seed_token ⟨b, T.labelAtomic hb, hp⟩)⟩,
      b, X, hb, hp, hY⟩, ?_⟩
    exact ((hY q.val).mpr ⟨a, ⟨ha, hX.2.2⟩, hq⟩).2
  · exact Or.inr ⟨⟨a, token_valid ha⟩, ⟨b, token_valid hb⟩, hp⟩

noncomputable def pairedCopy {d : D} (hd : M.Empty d) (X : D) : Domain (M := M) d :=
  (T.copy_exists (X := X) hd).choose

theorem pairedCopy_spec {d : D} (hd : M.Empty d) (X : D) :
    Copy (M := M) d X (T.pairedCopy hd X).val :=
  (T.copy_exists hd).choose_spec

theorem pairedCopy_part {d X Y : D} (hd : M.Empty d) :
    (model d).part (T.pairedCopy hd X) (T.pairedCopy hd Y) ↔ M.part X Y :=
  T.copy_part hd (T.pairedCopy_spec hd X) (T.pairedCopy_spec hd Y)

theorem pairedCopy_inj {d X Y : D} (hd : M.Empty d) :
    T.pairedCopy hd X = T.pairedCopy hd Y ↔ X = Y := by
  constructor
  · intro h
    apply T.partAntisymm
    · exact (T.pairedCopy_part hd).mp (h ▸ T.partRefl (T.pairedCopy hd Y).val)
    · exact (T.pairedCopy_part hd).mp (h ▸ T.partRefl (T.pairedCopy hd Y).val)
  · exact congrArg (T.pairedCopy hd)

theorem pairedCopy_atom {d a q : D} (hd : M.Empty d) (ha : M.Atom a) (hp : M.PairName d a q) :
    (T.pairedCopy hd a).val = q := by
  apply T.extensionality
  intro b
  rw [T.pairedCopy_spec hd a b]
  constructor
  · rintro ⟨c, ⟨_, hc⟩, hn⟩
    have hc' := ha c hc
    subst c
    have hu := (T.pair_name_exists hd.1 ha).choose_spec.2
    have eb : b = q := (hu b hn).trans (hu q hp).symm
    exact eb.symm ▸ T.atomicPart_self (T.pair_name_atom hp)
  · intro hb
    have e := T.pair_name_atom hp b hb.2
    exact ⟨a, T.atomicPart_self ha, e.symm ▸ hp⟩

theorem pairedCopy_label {d a X : D} (hd : M.Empty d) :
    (model d).labels (T.pairedCopy hd a) (T.pairedCopy hd X) ↔ M.labels a X := by
  constructor
  · rintro ⟨b, Y, hY, hb, hc⟩
    have eY : T.pairedCopy hd X = T.pairedCopy hd Y :=
      Subtype.ext (T.copy_functional hc (T.pairedCopy_spec hd Y))
    have eb : T.pairedCopy hd b = T.pairedCopy hd a :=
      Subtype.ext (T.pairedCopy_atom hd (T.labelAtomic hY) hb)
    exact (T.pairedCopy_inj hd).mp eb ▸ ((T.pairedCopy_inj hd).mp eY).symm ▸ hY
  · intro h
    obtain ⟨q, hq, _⟩ := T.pair_name_exists hd.1 (T.labelAtomic h)
    exact ⟨a, X, h, (T.pairedCopy_atom hd (T.labelAtomic h) hq).symm ▸ hq,
      T.pairedCopy_spec hd X⟩

theorem pairedLabel_iff {d : D} (hd : M.Empty d) {a X : Domain (M := M) d} :
    (model d).labels a X ↔ ∃ b Y, M.labels b Y ∧ a = T.pairedCopy hd b ∧ X = T.pairedCopy hd Y := by
  constructor
  · rintro ⟨b, Y, hY, hb, hc⟩
    exact ⟨b, Y, hY, Subtype.ext (T.pairedCopy_atom hd (T.labelAtomic hY) hb).symm,
      Subtype.ext (T.copy_functional hc (T.pairedCopy_spec hd Y))⟩
  · rintro ⟨b, Y, hY, rfl, rfl⟩
    exact (T.pairedCopy_label hd).mpr hY

theorem pairedCopy_atom_iff {d a : D} (hd : M.Empty d) :
    (model d).toLanguageStructure.Atom (T.pairedCopy hd a) ↔ M.Atom a := by
  constructor
  · intro h b hb
    exact (T.pairedCopy_inj hd).mp (h _ ((T.pairedCopy_part hd).mpr hb))
  · intro h
    obtain ⟨q, hq, _⟩ := T.pair_name_exists hd.1 h
    apply T.atom_iff.mpr
    rw [T.pairedCopy_atom hd h hq]
    exact T.pair_name_atom hq

theorem pairedCopy_empty {d a : D} (hd : M.Empty d) :
    (model d).toLanguageStructure.Empty (T.pairedCopy hd a) ↔ M.Empty a := by
  refine and_congr (T.pairedCopy_atom_iff hd) ⟨?_, ?_⟩
  · intro h ⟨X, hX⟩
    exact h ⟨_, (T.pairedCopy_label hd).mpr hX⟩
  · intro h ⟨X, hX⟩
    obtain ⟨b, Y, hY, hb, _⟩ := (T.pairedLabel_iff hd).mp hX
    exact h ⟨Y, ((T.pairedCopy_inj hd).mp hb).symm ▸ hY⟩

theorem pairedCopy_labeled {d X : D} (hd : M.Empty d) :
    (model d).toLanguageStructure.Labeled (T.pairedCopy hd X) ↔ M.Labeled X := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, Y, hY, _, hX⟩ := (T.pairedLabel_iff hd).mp ha
    exact ⟨b, ((T.pairedCopy_inj hd).mp hX).symm ▸ hY⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, (T.pairedCopy_label hd).mpr ha⟩

theorem pairedCopy_member {d X Y : D} (hd : M.Empty d) :
    (model d).toLanguageStructure.Member (T.pairedCopy hd X) (T.pairedCopy hd Y) ↔ M.Member X Y := by
  constructor
  · rintro ⟨a, ha, hpart⟩
    obtain ⟨b, Z, hZ, rfl, he⟩ := (T.pairedLabel_iff hd).mp ha
    exact ⟨b, ((T.pairedCopy_inj hd).mp he).symm ▸ hZ, (T.pairedCopy_part hd).mp hpart⟩
  · rintro ⟨a, ha, hp⟩
    exact ⟨_, (T.pairedCopy_label hd).mpr ha, (T.pairedCopy_part hd).mpr hp⟩

theorem pairedCopy_type {d X e : D} (hd : M.Empty d) :
    (model d).toLanguageStructure.HasType (T.pairedCopy hd X) (T.pairedCopy hd e) ↔ M.HasType X e :=
  and_congr (T.pairedCopy_labeled hd) (and_congr (T.pairedCopy_empty hd) (T.pairedCopy_part hd))

theorem pairedType_iff {d : D} (hd : M.Empty d) {X e : Domain (M := M) d} :
    (model d).toLanguageStructure.HasType X e ↔
      ∃ Y f, M.HasType Y f ∧ X = T.pairedCopy hd Y ∧ e = T.pairedCopy hd f := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h.1
    obtain ⟨b, Y, hY, _, rfl⟩ := (T.pairedLabel_iff hd).mp ha
    have hpart := (show M.AtomicPart e.val (T.pairedCopy hd Y).val from
      ⟨T.atom_iff.mp h.2.1.1, h.2.2⟩)
    obtain ⟨f, hf, hp⟩ := (T.pairedCopy_spec hd Y e.val).mp hpart
    have ef : e = T.pairedCopy hd f := Subtype.ext (T.pairedCopy_atom hd hf.1 hp).symm
    exact ⟨Y, f, (T.pairedCopy_type hd).mp (ef ▸ h), rfl, ef⟩
  · rintro ⟨Y, f, h, rfl, rfl⟩
    exact (T.pairedCopy_type hd).mpr h

theorem pairedStep_iff {d : D} (hd : M.Empty d) {a b : Domain (M := M) d} :
    (model d).toLanguageStructure.Step a b ↔
      ∃ e f, M.Step e f ∧ a = T.pairedCopy hd e ∧ b = T.pairedCopy hd f := by
  constructor
  · rintro ⟨X, Y, hx, hy, hm⟩
    obtain ⟨U, e, hu, rfl, rfl⟩ := (T.pairedType_iff hd).mp hx
    obtain ⟨V, f, hv, rfl, rfl⟩ := (T.pairedType_iff hd).mp hy
    exact ⟨e, f, ⟨U, V, hu, hv, (T.pairedCopy_member hd).mp hm⟩, rfl, rfl⟩
  · rintro ⟨e, f, ⟨U, V, hu, hv, hm⟩, rfl, rfl⟩
    exact ⟨_, _, (T.pairedCopy_type hd).mpr hu, (T.pairedCopy_type hd).mpr hv,
      (T.pairedCopy_member hd).mpr hm⟩

theorem pairedCopy_atomicPart {d a X : D} (hd : M.Empty d) :
    (model d).toLanguageStructure.AtomicPart (T.pairedCopy hd a) (T.pairedCopy hd X) ↔
      M.AtomicPart a X :=
  and_congr (T.pairedCopy_atom_iff hd) (T.pairedCopy_part hd)

theorem pairedCopy_parts_are_copies {d X : D} (hd : M.Empty d) {q : Domain (M := M) d}
    (hq : (model d).toLanguageStructure.AtomicPart q (T.pairedCopy hd X)) :
    ∃ a, M.AtomicPart a X ∧ q = T.pairedCopy hd a := by
  obtain ⟨a, ha, hp⟩ := (T.pairedCopy_spec hd X q.val).mp ⟨T.atom_iff.mp hq.1, hq.2⟩
  exact ⟨a, ha, Subtype.ext (T.pairedCopy_atom hd ha.1 hp).symm⟩

theorem pairedCopy_down {d X : D} (hd : M.Empty d) (h : M.Down X) :
    (model d).toLanguageStructure.Down (T.pairedCopy hd X) := by
  constructor
  · intro q hq
    obtain ⟨a, ha, rfl⟩ := T.pairedCopy_parts_are_copies hd hq
    exact (T.pairedCopy_empty hd).mpr (h.1 a ha)
  · intro q p hq hp
    obtain ⟨e, f, hs, eq, rfl⟩ := (T.pairedStep_iff hd).mp hp
    rw [eq]
    exact (T.pairedCopy_atomicPart hd).mpr (h.2 f e ((T.pairedCopy_atomicPart hd).mp hq) hs)

theorem pairedTrace {d : D} (hd : M.Empty d) {Z : Domain (M := M) d}
    (h : ∃ a, (model d).toLanguageStructure.AtomicPart (T.pairedCopy hd a) Z) :
    ∃ W, ∀ a, M.AtomicPart a W ↔
      (model d).toLanguageStructure.AtomicPart (T.pairedCopy hd a) Z := by
  let X := Z.val
  let P := fun a => ∃ q, M.PairName d a q ∧ M.AtomicPart q X
  have hP : Definable₁ M P := by first_order
  have he (a : D) : (model d).toLanguageStructure.AtomicPart (T.pairedCopy hd a) Z ↔ M.Atom a ∧ P a := by
    constructor
    · intro ha
      have hat := (T.pairedCopy_atom_iff hd).mp ha.1
      obtain ⟨q, hq, _⟩ := T.pair_name_exists hd.1 hat
      refine ⟨hat, q, hq, ?_⟩
      rw [← T.pairedCopy_atom hd hat hq]
      exact ⟨T.atom_iff.mp ha.1, ha.2⟩
    · rintro ⟨ha, q, hq, ⟨_, hp⟩⟩
      refine ⟨(T.pairedCopy_atom_iff hd).mpr ha, ?_⟩
      change M.part (T.pairedCopy hd a).val Z.val
      rwa [T.pairedCopy_atom hd ha hq]
  obtain ⟨a, ha⟩ := h
  obtain ⟨W, hW⟩ := T.atomicComprehension _ hP ⟨a, (he a).mp ha⟩
  exact ⟨W, fun a => (hW a).trans (he a).symm⟩

theorem pairedCopy_below {d a b : D} (hd : M.Empty d) :
    (model d).toLanguageStructure.Below (T.pairedCopy hd a) (T.pairedCopy hd b) ↔ M.Below a b := by
  constructor
  · rintro ⟨⟨ha, hb, h⟩, hn⟩
    refine ⟨⟨(T.pairedCopy_empty hd).mp ha, (T.pairedCopy_empty hd).mp hb, ?_⟩,
      fun e => hn ((T.pairedCopy_inj hd).mpr e)⟩
    intro Z hZ hbZ
    exact (T.pairedCopy_atomicPart hd).mp
      (h _ (T.pairedCopy_down hd hZ) ((T.pairedCopy_atomicPart hd).mpr hbZ))
  · rintro ⟨⟨ha, hb, h⟩, hn⟩
    refine ⟨⟨(T.pairedCopy_empty hd).mpr ha, (T.pairedCopy_empty hd).mpr hb, ?_⟩,
      fun e => hn ((T.pairedCopy_inj hd).mp e)⟩
    intro Z hZ hbZ
    obtain ⟨W, hW⟩ := T.pairedTrace hd ⟨b, hbZ⟩
    have hDown : M.Down W := by
      constructor
      · intro e he
        exact (T.pairedCopy_empty hd).mp (hZ.1 _ ((hW e).mp he))
      · intro e f he hf
        exact (hW f).mpr (hZ.2 _ _ ((hW e).mp he)
          ((T.pairedStep_iff hd).mpr ⟨f, e, hf, rfl, rfl⟩))
    exact (hW a).mp (h W hDown ((hW b).mpr hbZ))

theorem pairedBelow_are_copies {d : D} (hd : M.Empty d) {a b : Domain (M := M) d}
    (h : (model d).toLanguageStructure.Below a b) :
    ∃ e f, M.Below e f ∧ a = T.pairedCopy hd e ∧ b = T.pairedCopy hd f := by
  have copied {q : Domain (M := M) d} (hq : (model d).toLanguageStructure.Empty q)
      (hs : Seed (M := M) d q.val) : ∃ e, q = T.pairedCopy hd e := by
    obtain ⟨e, he, hp⟩ := hs
    exact ⟨e, Subtype.ext (T.pairedCopy_atom hd he hp).symm⟩
  have token {q : Domain (M := M) d} (hq : (model d).toLanguageStructure.Empty q) :
      Token (M := M) d q.val :=
    q.property _ (T.atomicPart_self (T.atom_iff.mp hq.1))
  have avoids {q : Domain (M := M) d} (hq : ¬ Seed (M := M) d q.val) :
      ∀ p, ¬ (model d).toLanguageStructure.Step q p ∧ ¬ (model d).toLanguageStructure.Step p q := by
    intro p
    have copyseed (x : D) (hx : M.Empty x) : Seed (M := M) d (T.pairedCopy hd x).val := by
      obtain ⟨q', hq', _⟩ := T.pair_name_exists hd.1 hx.1
      exact (T.pairedCopy_atom hd hx.1 hq').symm ▸ ⟨x, hx.1, hq'⟩
    constructor
    · intro hs
      obtain ⟨x, y, ⟨X, Y, hx, _, _⟩, eq, _⟩ := (T.pairedStep_iff hd).mp hs
      exact hq (eq.symm ▸ copyseed x hx.2.1)
    · intro hs
      obtain ⟨x, y, ⟨X, Y, _, hy, _⟩, _, eq⟩ := (T.pairedStep_iff hd).mp hs
      exact hq (eq.symm ▸ copyseed y hy.2.1)
  have hb : Seed (M := M) d b.val := by
    classical
    apply Classical.byContradiction
    intro hn
    have hAtom := h.1.2.1.1
    have hDown : (model d).toLanguageStructure.Down b := by
      constructor
      · intro q hq
        exact (hAtom _ hq.2).symm ▸ h.1.2.1
      · intro q p hq hp
        exact ((avoids hn p).2 ((hAtom _ hq.2) ▸ hp)).elim
    have hab := h.1.2.2 b hDown ⟨hAtom, T.partRefl b.val⟩
    exact h.2 (hAtom _ hab.2)
  obtain ⟨f, rfl⟩ := copied h.1.2.1 hb
  have hf := (T.pairedCopy_empty hd).mp h.1.2.1
  have ha : Seed (M := M) d a.val := by
    letI : Nonempty D := ⟨d⟩
    have hDef : Definable₁ M M.Empty := by first_order
    obtain ⟨Z, hZ⟩ := T.atomicComprehension _ hDef ⟨f, hf.1, hf⟩
    have hDown : M.Down Z :=
      ⟨fun g hg => ((hZ g).mp hg).2, fun g e _ he =>
        (hZ e).mpr ⟨(Core.step_reach he).1.1, (Core.step_reach he).1⟩⟩
    have hbZ := (T.pairedCopy_atomicPart hd).mpr ((hZ f).mpr ⟨hf.1, hf⟩)
    obtain ⟨g, hg, eq⟩ := T.pairedCopy_parts_are_copies hd
      (h.1.2.2 _ (T.pairedCopy_down hd hDown) hbZ)
    obtain ⟨q, hq, _⟩ := T.pair_name_exists hd.1 hg.1
    have eq' := congrArg Subtype.val eq
    rw [T.pairedCopy_atom hd hg.1 hq] at eq'
    exact eq'.symm ▸ ⟨g, hg.1, hq⟩
  obtain ⟨e, rfl⟩ := copied h.1.1 ha
  exact ⟨e, f, (T.pairedCopy_below hd).mp h, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
private def copyFormula (d : D) : Defined M 2 (fun v => Copy (M := M) d (v 0) (v 1)) := by
  open_formula

theorem pairedUnary_definable {d : D} (hd : M.Empty d)
    (f : Paired.Formula) (v : Nat → Domain (M := M) d) :
    Definable₁ M (fun x => f.realize (model d) (assign v 0 (T.pairedCopy hd x))) := by
  let Q := (translation (M := M) d).unary f v
  let F := copyFormula (M := M) d
  let G : OpenFormula D 1 := .ex (.conj (F.formula.subst (fun i => .var (if i = 0 then 1 else 0)))
    (Q.subst (fun _ => .var 0)))
  obtain ⟨g, w, hg⟩ := G.definable₁ M d
  refine ⟨g, w, fun x => Iff.trans ?_ (hg x)⟩
  have h (y : D) : (F.formula.subst (fun i => .var (if i = 0 then 1 else 0))).eval M
      (extend y (fun _ : Fin 1 => x)) ↔ Copy (M := M) d x y := by
    rw [OpenFormula.eval_subst]
    exact (F.correct _).trans Iff.rfl
  change _ ↔ ∃ y, _ ∧ _
  constructor
  · intro hx
    exact ⟨_, (h _).mpr (T.pairedCopy_spec hd x),
      (OpenFormula.eval_subst ..).mpr (((translation d).unary_correct f v _).mpr hx)⟩
  · rintro ⟨y, hy, hp⟩
    have e := T.copy_functional ((h y).mp hy) (T.pairedCopy_spec hd x)
    subst y
    exact ((translation d).unary_correct f v _).mp ((OpenFormula.eval_subst ..).mp hp)

theorem pairedBinary_definable {d : D} (hd : M.Empty d)
    (f : Paired.Formula) (v : Nat → Domain (M := M) d) :
    Definable₂ M (fun x y => f.realize (model d)
      (assign (assign v 0 (T.pairedCopy hd x)) 1 (T.pairedCopy hd y))) := by
  let Q := (translation (M := M) d).binary f v
  let F := copyFormula (M := M) d
  let X : OpenFormula D 4 := F.formula.subst (fun i => .var (if i = 0 then 3 else 1))
  let Y : OpenFormula D 4 := F.formula.subst (fun i => .var (if i = 0 then 2 else 0))
  let G : OpenFormula D 2 := .ex (.ex (.conj X (.conj Y (Q.subst (fun i => .var (if i = 0 then 0 else 1))))))
  obtain ⟨g, w, hg⟩ := G.definable₂ M d
  refine ⟨g, w, fun x y => Iff.trans ?_ (hg x y)⟩
  have hx (a b : D) : X.eval M (extend b (extend a (extend y (fun _ : Fin 1 => x)))) ↔
      Copy (M := M) d x a := by
    rw [OpenFormula.eval_subst]
    exact (F.correct _).trans Iff.rfl
  have hy (a b : D) : Y.eval M (extend b (extend a (extend y (fun _ : Fin 1 => x)))) ↔
      Copy (M := M) d y b := by
    rw [OpenFormula.eval_subst]
    exact (F.correct _).trans Iff.rfl
  have hq (a b : D) : (Q.subst (fun i => .var (if i = 0 then 0 else 1))).eval M
      (extend b (extend a (extend y (fun _ : Fin 1 => x)))) ↔
      Q.eval M (extend b (fun _ => a)) := by
    rw [OpenFormula.eval_subst]
    apply Iff.of_eq
    congr 1
    funext i
    refine Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
  change _ ↔ ∃ a b, _ ∧ _ ∧ _
  constructor
  · intro hp
    exact ⟨_, _, (hx _ _).mpr (T.pairedCopy_spec hd x), (hy _ _).mpr (T.pairedCopy_spec hd y),
      (hq _ _).mpr (((translation d).binary_correct f v _ _).mpr hp)⟩
  · rintro ⟨a, b, ha, hb, hp⟩
    have ea := T.copy_functional ((hx a b).mp ha) (T.pairedCopy_spec hd x)
    have eb := T.copy_functional ((hy a b).mp hb) (T.pairedCopy_spec hd y)
    subst a
    subst b
    exact ((translation d).binary_correct f v _ _).mp ((hq _ _).mp hp)

set_option maxHeartbeats 2000000 in
theorem pairedAtomicComprehension {d : D}
    (f : Paired.Formula) (v : Nat → Domain (M := M) d)
    (h : ∃ a, (model d).toLanguageStructure.Atom a ∧ f.realize (model d) (assign v 0 a)) :
    ∃ Z, (model d).toLanguageStructure.Fusion (fun a => f.realize (model d) (assign v 0 a)) Z := by
  let Q := (translation (M := M) d).unary f v
  let F : Defined M 1 (fun v => Token (M := M) d (v 0)) := by open_formula
  let G := OpenFormula.conj F.formula Q
  let P := fun q => G.eval M (fun _ => q)
  have hP : Definable₁ M P := G.definable₁ M d
  have rel (a : Domain (M := M) d) (ha : M.Atom a.val) :
      P a.val ↔ f.realize (model d) (assign v 0 a) := by
    change (_ ∧ _) ↔ _
    exact ⟨fun hh => ((translation d).unary_correct f v a).mp hh.2,
      fun hh => ⟨(F.correct _).mpr (a.property _ (T.atomicPart_self ha)),
        ((translation d).unary_correct f v a).mpr hh⟩⟩
  obtain ⟨a, ha, hfa⟩ := h
  have hat := T.atom_iff.mp ha
  obtain ⟨Z, hZ⟩ := T.atomicComprehension _ hP ⟨a.val, hat, (rel a hat).mpr hfa⟩
  have valid : Valid (M := M) d Z := fun q hq => (F.correct _).mp ((hZ q).mp hq).2.1
  refine ⟨⟨Z, valid⟩, ?_⟩
  intro b
  constructor
  · intro hb
    exact ⟨hb.1, (rel b (T.atom_iff.mp hb.1)).mp
      ((hZ b.val).mp ⟨T.atom_iff.mp hb.1, hb.2⟩).2⟩
  · rintro ⟨hb, hf⟩
    exact ⟨hb, ((hZ b.val).mpr ⟨T.atom_iff.mp hb, (rel b (T.atom_iff.mp hb)).mpr hf⟩).2⟩

theorem pairedMember_is_copy {d : D} (hd : M.Empty d) {X Y : Domain (M := M) d}
    (h : (model d).toLanguageStructure.Member X Y) : ∃ x, X = T.pairedCopy hd x := by
  obtain ⟨a, ha, _⟩ := h
  obtain ⟨b, x, _, _, hx⟩ := (T.pairedLabel_iff hd).mp ha
  exact ⟨x, hx⟩

theorem pairedTyped_copy {d : D} (hd : M.Empty d) {a : Domain (M := M) d} :
    (model d).IsType a ↔ ∃ e, M.Empty e ∧ a = T.pairedCopy hd e := by
  constructor
  · rintro ⟨he, X, hX, hp⟩
    obtain ⟨Y, e, h, _, hEq⟩ := (T.pairedType_iff hd).mp ⟨hX, he, hp⟩
    exact ⟨e, h.2.1, hEq⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨X, hX⟩ := T.restriction e he
    have h := (T.pairedCopy_type hd).mpr hX
    exact ⟨h.2.1, _, h.1, h.2.2⟩

theorem pairedSuccessor {d : D} (hd : M.Empty d) (f : Paired.Formula)
    (v : Nat → Domain (M := M) d)
    (h : ∃ e, (model d).toLanguageStructure.Empty e ∧
      ∀ x, f.realize (model d) (assign v 0 x) → (model d).toLanguageStructure.HasType x e) :
    ∃ Y, (model d).toLanguageStructure.Labeled Y ∧
      (model d).toLanguageStructure.Extension (fun x => f.realize (model d) (assign v 0 x)) Y := by
  classical
  let p := fun x => f.realize (model d) (assign v 0 (T.pairedCopy hd x))
  obtain ⟨e, _, he⟩ := h
  have hOld : ∃ g, M.Empty g ∧ ∀ x, p x → M.HasType x g := by
    by_cases hex : ∃ x, p x
    · obtain ⟨x, hx⟩ := hex
      obtain ⟨y, g, ht, _, rfl⟩ := (T.pairedType_iff hd).mp (he _ hx)
      exact ⟨g, ht.2.1, fun y hy => (T.pairedCopy_type hd).mp (he _ hy)⟩
    · exact ⟨d, hd, fun x hx => (hex ⟨x, hx⟩).elim⟩
  obtain ⟨Y, hY, hExt⟩ := T.successorComprehension p (T.pairedUnary_definable hd f v) hOld
  refine ⟨_, (T.pairedCopy_labeled hd).mpr hY, ?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := T.pairedMember_is_copy hd hx
    exact (hExt a).mp ((T.pairedCopy_member hd).mp hx)
  · intro hx
    obtain ⟨a, g, ht, rfl, _⟩ := (T.pairedType_iff hd).mp (he _ hx)
    exact (T.pairedCopy_member hd).mpr ((hExt a).mpr hx)

theorem pairedLimit {d : D} (hd : M.Empty d) (f : Paired.Formula)
    (v : Nat → Domain (M := M) d) (e : Domain (M := M) d)
    (h₀ : ∃ x, f.realize (model d) (assign v 0 x))
    (h₁ : ∀ x, f.realize (model d) (assign v 0 x) →
      ∃ b, (model d).toLanguageStructure.HasType x b ∧ (model d).toLanguageStructure.Below b e)
    (h₂ : ∀ a, (model d).toLanguageStructure.Below a e → ∃ x b,
      f.realize (model d) (assign v 0 x) ∧ (model d).toLanguageStructure.HasType x b ∧
      (model d).toLanguageStructure.Below a b ∧ (model d).toLanguageStructure.Below b e) :
    ∃ Y, (model d).toLanguageStructure.HasType Y e ∧
      (model d).toLanguageStructure.Extension (fun x => f.realize (model d) (assign v 0 x)) Y := by
  let p := fun x => f.realize (model d) (assign v 0 (T.pairedCopy hd x))
  obtain ⟨x, hx⟩ := h₀
  obtain ⟨b, hb, hbe⟩ := h₁ x hx
  obtain ⟨g, j, hgj, _, rfl⟩ := T.pairedBelow_are_copies hd hbe
  obtain ⟨y, k, hyk, rfl, _⟩ := (T.pairedType_iff hd).mp hb
  have hOld₁ : ∀ x, p x → ∃ a, M.HasType x a ∧ M.Below a j := by
    intro X hX
    obtain ⟨s, hs, hsj⟩ := h₁ _ hX
    obtain ⟨U, i, hUi, hEq, rfl⟩ := (T.pairedType_iff hd).mp hs
    exact ⟨i, ((T.pairedCopy_inj hd).mp hEq).symm ▸ hUi, (T.pairedCopy_below hd).mp hsj⟩
  have hOld₂ : ∀ a, M.Below a j → ∃ x b, p x ∧ M.HasType x b ∧ M.Below a b := by
    intro a ha
    obtain ⟨X, s, hX, hs, has, _⟩ := h₂ _ ((T.pairedCopy_below hd).mpr ha)
    obtain ⟨U, i, hUi, rfl, rfl⟩ := (T.pairedType_iff hd).mp hs
    exact ⟨U, i, hX, hUi, (T.pairedCopy_below hd).mp has⟩
  obtain ⟨Z, hZ, hExt⟩ := T.limitComprehension p j (T.pairedUnary_definable hd f v)
    hgj.1.2.1 ⟨y, hx⟩ hOld₁ hOld₂
  refine ⟨_, (T.pairedCopy_type hd).mpr hZ, ?_⟩
  intro X
  constructor
  · intro hX
    obtain ⟨U, rfl⟩ := T.pairedMember_is_copy hd hX
    exact (hExt U).mp ((T.pairedCopy_member hd).mp hX)
  · intro hX
    obtain ⟨e, he, _⟩ := h₁ _ hX
    obtain ⟨U, i, hUi, rfl, _⟩ := (T.pairedType_iff hd).mp he
    exact (T.pairedCopy_member hd).mpr ((hExt U).mpr hX)

theorem pairedSize {d : D} (hd : M.Empty d) (f : Paired.Formula)
    (v : Nat → Domain (M := M) d) (X : Domain (M := M) d)
    (hX : (model d).toLanguageStructure.Labeled X)
    (h : ∀ x, (model d).toLanguageStructure.Member x X →
      ∃! e, (model d).IsType e ∧ f.realize (model d) (assign (assign v 0 x) 1 e)) :
    ∃ b, (model d).IsType b ∧ ∀ x e, (model d).toLanguageStructure.Member x X →
      (model d).IsType e → f.realize (model d) (assign (assign v 0 x) 1 e) →
      (model d).toLanguageStructure.Below e b := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, Y, hY, _, rfl⟩ := (T.pairedLabel_iff hd).mp ha
  let p := fun x y => f.realize (model d)
    (assign (assign v 0 (T.pairedCopy hd x)) 1 (T.pairedCopy hd y))
  have hUnique : ∀ x, M.Member x Y → ∃! e, M.Empty e ∧ p x e := by
    intro x hx
    obtain ⟨e, ⟨he, hf⟩, heU⟩ := h _ ((T.pairedCopy_member hd).mpr hx)
    obtain ⟨g, hg, rfl⟩ := (T.pairedTyped_copy hd).mp he
    refine ⟨g, ⟨hg, hf⟩, ?_⟩
    intro j hj
    apply (T.pairedCopy_inj hd).mp
    exact heU _ ⟨(T.pairedTyped_copy hd).mpr ⟨j, hj.1, rfl⟩, hj.2⟩
  obtain ⟨g, hg, hgBound⟩ := T.cofinalBoundedness p (T.pairedBinary_definable hd f v)
    Y ⟨b, hY⟩ hUnique
  refine ⟨_, (T.pairedTyped_copy hd).mpr ⟨g, hg, rfl⟩, ?_⟩
  intro x e hx he hf
  obtain ⟨a, rfl⟩ := T.pairedMember_is_copy hd hx
  obtain ⟨j, hj, rfl⟩ := (T.pairedTyped_copy hd).mp he
  exact (T.pairedCopy_below hd).mpr (hgBound a j ((T.pairedCopy_member hd).mp hx) hj hf)

theorem pairedFoundation {d : D} (hd : M.Empty d) (Z : Domain (M := M) d)
    (hZ : ∀ a, (model d).toLanguageStructure.AtomicPart a Z → (model d).IsType a) :
    ∃! r, (model d).toLanguageStructure.AtomicPart r Z ∧
      ∀ a, (model d).toLanguageStructure.AtomicPart a Z → a ≠ r →
        (model d).toLanguageStructure.Below r a := by
  obtain ⟨q, hq⟩ := T.atomicity Z.val
  let a : Domain (M := M) d := ⟨q, T.down_valid Z.property hq.2⟩
  have ha : (model d).toLanguageStructure.AtomicPart a Z := ⟨T.atom_iff.mpr hq.1, hq.2⟩
  obtain ⟨e, _, he⟩ := (T.pairedTyped_copy hd).mp (hZ _ ha)
  obtain ⟨W, hW⟩ := T.pairedTrace hd ⟨e, he ▸ ha⟩
  have hWEmpty : M.EmptyAggregate W :=
    fun x hx => (T.pairedCopy_empty hd).mp (hZ _ ((hW x).mp hx)).1
  obtain ⟨r, ⟨hr, hrLeast⟩, hrUnique⟩ := T.leastEmptyPart W hWEmpty
  refine ⟨T.pairedCopy hd r, ⟨(hW r).mp hr, ?_⟩, ?_⟩
  · intro b hb hne
    obtain ⟨s, _, rfl⟩ := (T.pairedTyped_copy hd).mp (hZ _ hb)
    exact (T.pairedCopy_below hd).mpr (hrLeast s ((hW s).mpr hb)
      (fun h => hne ((T.pairedCopy_inj hd).mpr h)))
  · rintro b ⟨hb, hLeast⟩
    obtain ⟨s, _, rfl⟩ := (T.pairedTyped_copy hd).mp (hZ _ hb)
    apply (T.pairedCopy_inj hd).mpr
    exact hrUnique s ⟨(hW s).mpr hb, fun t ht he =>
      (T.pairedCopy_below hd).mp (hLeast _ ((hW t).mp ht)
        fun e => he ((T.pairedCopy_inj hd).mp e))⟩

theorem pairedInfinity {d : D} (hd : M.Empty d) :
    ∃ e, (model (M := M) d).toLanguageStructure.Limit e := by
  obtain ⟨e, he, ⟨a, ha⟩, hcofinal⟩ := T.infinity
  refine ⟨T.pairedCopy hd e, (T.pairedCopy_empty hd).mpr he,
    ⟨T.pairedCopy hd a, (T.pairedCopy_below hd).mpr ha⟩, ?_⟩
  intro b hb
  obtain ⟨i, j, hij, rfl, eq⟩ := T.pairedBelow_are_copies hd hb
  have ei := (T.pairedCopy_inj hd).mp eq
  have hi : M.Below i e := ei.symm ▸ hij
  obtain ⟨k, hik, hke⟩ := hcofinal i hi
  exact ⟨T.pairedCopy hd k, (T.pairedCopy_below hd).mpr hik, (T.pairedCopy_below hd).mpr hke⟩

theorem pairedBase {d : D} (hd : M.Empty d) : Paired.BaseTheory (model (M := M) d) where
  inhabited := ⟨T.pairedCopy hd d⟩
  partRefl X := T.partRefl X.val
  partAntisymm h k := Subtype.ext (T.partAntisymm h k)
  partTrans h k := T.partTrans h k
  supplementation := by
    intro X Y hn
    obtain ⟨Z, hZ, h⟩ := T.supplementation hn
    exact ⟨⟨Z, T.down_valid X.property hZ⟩, hZ, fun ⟨W, h₁, h₂⟩ => h ⟨W.val, h₁, h₂⟩⟩
  atomicity X := by
    obtain ⟨a, ha⟩ := T.atomicity X.val
    exact ⟨⟨a, T.down_valid X.property ha.2⟩, T.atom_iff.mpr ha.1, ha.2⟩
  atomicComprehension := T.pairedAtomicComprehension
  labelIdentity := by
    intro a b X Y h₁ h₂
    obtain ⟨p, U, hp, rfl, rfl⟩ := (T.pairedLabel_iff hd).mp h₁
    obtain ⟨q, V, hq, rfl, rfl⟩ := (T.pairedLabel_iff hd).mp h₂
    exact (T.pairedCopy_inj hd).trans ((T.labelBijective hp hq).trans (T.pairedCopy_inj hd).symm)
  atomicLabels := by
    intro a X h
    obtain ⟨p, U, hp, rfl, rfl⟩ := (T.pairedLabel_iff hd).mp h
    exact (T.pairedCopy_atom_iff hd).mpr (T.labelAtomic hp)
  uniqueEmpty := by
    intro a X ha
    obtain ⟨b, U, hU, rfl, rfl⟩ := (T.pairedLabel_iff hd).mp ha
    obtain ⟨e, ⟨he, heU⟩, heu⟩ := T.uniqueEmpty hU
    refine ⟨T.pairedCopy hd e, ⟨(T.pairedCopy_empty hd).mpr he, (T.pairedCopy_part hd).mpr heU⟩, ?_⟩
    intro f hf
    obtain ⟨Y, g, hg, _, rfl⟩ := (T.pairedType_iff hd).mp
      (show (model d).toLanguageStructure.HasType (T.pairedCopy hd U) f from
        ⟨⟨_, (T.pairedCopy_label hd).mpr hU⟩, hf⟩)
    exact (T.pairedCopy_inj hd).mpr (heu g
      ⟨(T.pairedCopy_empty hd).mp hf.1, (T.pairedCopy_part hd).mp hf.2⟩)
  rawIrreflexive := by
    intro e he
    obtain ⟨a, b, hab, ea, eb⟩ := (T.pairedStep_iff hd).mp he
    exact T.irreflexiveDescent a (((T.pairedCopy_inj hd).mp (ea.symm.trans eb)).symm ▸ hab)
  foundation := T.pairedFoundation hd
  successor := T.pairedSuccessor hd
  limit f v e _ := T.pairedLimit hd f v e
  infinity := T.pairedInfinity hd
  restriction _ := T.paired_restriction hd
  pairFunctional := T.pair_functional
  pairIdentity := T.pair_identity
  pairAtomicity := T.pair_atomicity
  pairExclusion := T.pair_excluded hd
  pairTotality := T.pair_totality
  size := T.pairedSize hd

/-- Relative model existence for the full paired language and every
axiom preceding internal Empty-Label Definability. -/
theorem exists_pairedBase :
    ∃ (A : Type u) (K : Paired.Structure A), Paired.BaseTheory K := by
  obtain ⟨d, hd⟩ := T.infinity
  exact ⟨_, model d, T.pairedBase hd.1⟩

end Mereology.Core
