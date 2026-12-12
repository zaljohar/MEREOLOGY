import Mereology.PrivateLimitNameOrder
import Mereology.OperationalOrderChoice
import Mereology.OperationalBoundedClasses
import Mereology.OperationalClassSelection

namespace Mereology.Paired.PrivateLimit.QuotientOrder

open CoreRestriction

universe u
variable {D : Type u} {M : Structure D} (T : PrivateLimitTheory M)
variable {d : Domain M} (hd : (model M).Empty d)

abbrev QuotientSets := (core T.toBaseTheory).Sets hd

private abbrev C := core T.toBaseTheory
private abbrev K := model M

def NamedCode (q : Domain M) (k : NameKey D) : Prop :=
  ∃ x : Domain M, K.labels q x ∧ Output M k x.val

def NamedSet (X : QuotientSets T hd) (k : NameKey D) : Prop :=
  ∃ q : Domain M, ∃ hq : K.IsGraphCode d q,
    (C T).mkSet hd q hq = X ∧ NamedCode q k

theorem namedSet_injective {X Y : QuotientSets T hd} {k : NameKey D}
    (hX : NamedSet T hd X k) (hY : NamedSet T hd Y k) : X = Y := by
  obtain ⟨q,hq,rfl,x,hqx,hx⟩ := hX
  obtain ⟨r,hr,rfl,y,hry,hy⟩ := hY
  have hxy : x = y := Subtype.ext (output_unique hx hy)
  have eq := ((C T).labelBijective hqx hry).mpr hxy
  subst r
  rfl

include T in
private theorem select {p : Domain M → Prop} (hDef : Definable₁ K p)
    (hCodes : ∀ q, p q → K.IsGraphCode d q) (hne : ∃ q, p q) :
    ∃ k q, NamedCode q k ∧ p q ∧
      ∀ j r, NamedCode r j → p r → j = k ∨ k.Lt M j := by
  obtain ⟨f,v,hfv⟩ := paired_unary hDef
  obtain ⟨q,hq⟩ := hne
  obtain ⟨x,hx⟩ := graph_code_label (hCodes q hq)
  obtain ⟨k,a,y,hy,ha,hf,hLeast⟩ := least_selected_label T f v
    ⟨q.val,x.val,hx,(hfv q.val).mpr ⟨q.property,hq⟩⟩
  obtain ⟨hv,hp⟩ := (hfv a).mp hf
  let A : Domain M := ⟨a,hv⟩
  let Y : Domain M := ⟨y,labeled_valid ⟨a,ha⟩⟩
  refine ⟨k,A,⟨Y,ha,hy⟩,hp,?_⟩
  rintro j r ⟨z,hr,hz⟩ hp
  exact (hLeast j r.val z.val hz hr ((hfv r.val).mpr ⟨r.property,hp⟩)).imp And.left id

set_option maxHeartbeats 3000000 in
private theorem equivalent_selection {E : Type u} (K : LanguageStructure E) (d x : E) :
    Definable₁ K (fun q => K.IsGraphCode d q ∧ K.EquivalentCodes d q x) := by first_order

set_option maxHeartbeats 3000000 in
private theorem class_selection {E : Type u} (K : LanguageStructure E) (d a : E) :
    Definable₁ K (fun q => K.IsGraphCode d q ∧ K.AtomicPart q a) := by first_order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem exists_least_key (X : QuotientSets T hd) :
    ∃ k, NamedSet T hd X k ∧ ∀ j, NamedSet T hd X j → j = k ∨ k.Lt M j := by
  obtain ⟨x,hx,rfl⟩ := (C T).readCode_surj hd .set X
  let P (q : Domain M) := K.IsGraphCode d q ∧ K.EquivalentCodes d q x
  have hDef : Definable₁ K P := equivalent_selection K d x
  obtain ⟨k,q,hk,⟨hq,he⟩,hmin⟩ := select T hDef
    (fun _ h => h.1) ⟨x,hx,(C T).code_refl hd hx⟩
  refine ⟨k,⟨q,hq,((C T).mkSet_eq_iff hd hq hx).mpr he,hk⟩,?_⟩
  rintro j ⟨r,hr,he,hn⟩
  exact hmin j r hn ⟨hr,((C T).mkSet_eq_iff hd hr hx).mp he⟩

noncomputable def leastKey (X : QuotientSets T hd) : NameKey D :=
  (exists_least_key T hd X).choose

theorem leastKey_named (X : QuotientSets T hd) :
    NamedSet T hd X (leastKey T hd X) :=
  (exists_least_key T hd X).choose_spec.1

theorem leastKey_min (X : QuotientSets T hd) (k : NameKey D)
    (h : NamedSet T hd X k) : k = leastKey T hd X ∨ (leastKey T hd X).Lt M k :=
  (exists_least_key T hd X).choose_spec.2 k h

def KeyLess (X Y : QuotientSets T hd) : Prop := (leastKey T hd X).Lt M (leastKey T hd Y)

private theorem leastKey_types (X : QuotientSets T hd) : (leastKey T hd X).Types M := by
  obtain ⟨_,_,_,_,_,h⟩ := leastKey_named T hd X
  exact output_types h

theorem keyLess_irrefl (X : QuotientSets T hd) : ¬ KeyLess T hd X X :=
  NameKey.lt_irrefl _

theorem keyLess_trans {X Y Z : QuotientSets T hd} (hXY : KeyLess T hd X Y)
    (hYZ : KeyLess T hd Y Z) : KeyLess T hd X Z :=
  T.toBaseTheory.key_lt_trans (leastKey_types T hd X) (leastKey_types T hd Y) hXY hYZ

theorem keyLess_total (X Y : QuotientSets T hd) :
    KeyLess T hd X Y ∨ X = Y ∨ KeyLess T hd Y X := by
  rcases T.toBaseTheory.key_trichotomy (leastKey_types T hd X) (leastKey_types T hd Y) with e | h | h
  · exact .inr (.inl (namedSet_injective T hd (e ▸ leastKey_named T hd X) (leastKey_named T hd Y)))
  · exact .inl h
  · exact .inr (.inr h)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem keyLess_least (A : Core.Classes K d)
    (hne : ∃ X : QuotientSets T hd, ((C T).quotientModel hd).inClass X A) :
    ∃ X : QuotientSets T hd, ((C T).quotientModel hd).inClass X A ∧
      ∀ Y : QuotientSets T hd, ((C T).quotientModel hd).inClass Y A → Y ≠ X → KeyLess T hd X Y := by
  obtain ⟨X,hX⟩ := hne
  obtain ⟨x,hx,rfl⟩ := (C T).readCode_surj hd .set X
  let a := A.val
  let P (q : Domain M) := K.IsGraphCode d q ∧ K.AtomicPart q a
  have hDef : Definable₁ K P := class_selection K d a
  obtain ⟨k,q,hk,⟨hq,hqa⟩,hmin⟩ := select T hDef (fun _ h => h.1) ⟨x,hx,hX⟩
  let X := (C T).mkSet hd q hq
  have hK : NamedSet T hd X k := ⟨q,hq,rfl,hk⟩
  have hleastEq : k = leastKey T hd X := by
    rcases leastKey_min T hd X k hK with h | h
    · exact h
    · obtain ⟨z,_,hkOut⟩ := hk
      obtain ⟨r,hr,he,hn⟩ := leastKey_named T hd X
      have ha : K.AtomicPart r a := by
        change ((C T).quotientModel hd).inClass ((C T).mkSet hd r hr) A
        rw [he]
        exact hqa
      rcases hmin _ r hn ⟨hr,ha⟩ with e | h'
      · exact e.symm
      · exact (NameKey.lt_irrefl _ (T.toBaseTheory.key_lt_trans (output_types hkOut)
          (leastKey_types T hd X) h' h)).elim
  refine ⟨X,hqa,?_⟩
  intro Y hY hne
  obtain ⟨r,hr,he,hn⟩ := leastKey_named T hd Y
  have hAr : K.AtomicPart r a := by
    change ((C T).quotientModel hd).inClass ((C T).mkSet hd r hr) A
    rw [he]
    exact hY
  rcases hmin _ r hn ⟨hr,hAr⟩ with e | h
  · exact (hne (namedSet_injective T hd (e ▸ leastKey_named T hd Y) hK)).elim
  · change (leastKey T hd X).Lt M (leastKey T hd Y)
    rwa [← hleastEq]


private theorem key_stage_bound {X Y : QuotientSets T hd} (h : KeyLess T hd X Y) :
    ∃ q, ∃ hq : K.IsGraphCode d q, (C T).mkSet hd q hq = X ∧
      ∃ Z : Domain M, K.labels q Z ∧ M.Stage (leastKey T hd Y).cutoff Z.val := by
  obtain ⟨q,hq,he,Z,hZ,hout⟩ := leastKey_named T hd X
  refine ⟨q,hq,he,Z,hZ,?_⟩
  rcases NameKey.lt_cutoff h with hn | heq
  · have hl : M.labels q.val Z.val := hZ
    obtain ⟨e,he,_⟩ := T.uniqueEmpty hl
    have hType : M.toLanguageStructure.HasType Z.val e := ⟨⟨q.val,hl⟩,he⟩
    have hs := (T.stage_set_iff hType).mp (output_stage hout)
    exact (T.stage_set_iff hType).mpr (T.toBaseTheory.below_trans_on_types
      ⟨he.1,Z.val,hType.1,he.2⟩ (leastKey_types T hd X).1 hs hn)
  · exact heq ▸ output_stage hout

private theorem relation_template_correct {U Cl : Type u} {N : TwoSortedModel U Cl}
    (g : N.domain .class) (X Y : N.domain .set) :
    ((ClassTemplate.classRelation .zero (.succ .zero) (.succ (.succ .zero))).fix (s := .class) g).holds
      (ClassTemplate.val2 N (s := .set) (t := .set) X Y) ↔
        TwoSortedSetAxioms.ClassRelation N g X Y := by
  let p : ClassTemplate N [.class,.set,.set] :=
    ClassTemplate.classRelation .zero (.succ .zero) (.succ (.succ .zero))
  let v := ClassTemplate.val2 N (s := .set) (t := .set) X Y
  exact (ClassTemplate.holds_fix p g v).trans
    (ClassTemplate.holds_classRelation .zero (.succ .zero) (.succ (.succ .zero))
      (v.push (s := .class) g))

private theorem predecessor_template_correct {U Cl : Type u} {N : TwoSortedModel U Cl}
    (g : N.domain .class) (X Y : N.domain .set) :
    (((ClassTemplate.classRelation .zero (.succ (.succ .zero)) (.succ .zero)).fix
        (s := .class) g).fix (s := .set) Y).holds (N.noParams.push (s := .set) X) ↔
      TwoSortedSetAxioms.ClassRelation N g X Y := by
  let p : ClassTemplate N [.class,.set,.set] :=
    ClassTemplate.classRelation .zero (.succ (.succ .zero)) (.succ .zero)
  let v := N.noParams.push (s := .set) X
  exact (ClassTemplate.holds_fix (p.fix (s := .class) g) Y v).trans
    ((ClassTemplate.holds_fix p g (v.push (s := .set) Y)).trans
      (ClassTemplate.holds_classRelation .zero (.succ (.succ .zero)) (.succ .zero)
        ((v.push (s := .set) Y).push (s := .class) g)))

/-- Representation of the canonical comparison suffices for set-likeness.
The predecessor class is bounded using the cutoff of the upper ON name. -/
noncomputable def keyOrderOfRepresentation
    (g : Core.Classes K d)
    (h : ∀ X Y : QuotientSets T hd,
      TwoSortedSetAxioms.ClassRelation ((C T).quotientModel hd) g X Y ↔ KeyLess T hd X Y) :
    SetLikeClassOrder ((C T).quotientModel hd) where
  domain := fun _ => True
  lt := KeyLess T hd
  spec := (ClassTemplate.classRelation .zero (.succ .zero) (.succ (.succ .zero))).fix (s := .class) g
  spec_correct := fun X Y =>
    (relation_template_correct (N := (C T).quotientModel hd) g X Y).trans (h X Y)
  endpoints := fun _ => ⟨trivial,trivial⟩
  irrefl := keyLess_irrefl T hd
  trans := keyLess_trans T hd
  total := fun {_ _} _ _ => keyLess_total T hd _ _
  least := by
    intro A hA
    obtain ⟨X,hX,hLeast⟩ := keyLess_least T hd A
      (by obtain ⟨X,_,hX⟩ := hA; exact ⟨X,hX⟩)
    exact ⟨X,trivial,hX,fun Y _ hY hn => hLeast Y hY hn⟩
  segment := by
    intro Y _
    let N := (C T).quotientModel hd
    let F : ClassTemplate N [.set] :=
      ((ClassTemplate.classRelation .zero (.succ (.succ .zero)) (.succ .zero)).fix (s := .class) g).fix (s := .set) Y
    obtain ⟨A,hA⟩ := ClassTemplate.comprehension ((C T).quotient_axioms hd) F
    have ha (X : QuotientSets T hd) : N.inClass X A ↔ KeyLess T hd X Y :=
      (hA X).trans ((predecessor_template_correct (N := N) g X Y).trans (h X Y))
    let k := leastKey T hd Y
    have kt := (leastKey_types T hd Y).1
    let t : Domain M := ⟨k.cutoff,atom_valid kt.1.1 kt.2⟩
    obtain ⟨S,hS⟩ := set_of_class_at_cutoff T.toBaseTheory hd A t ((empty_iff T.toBaseTheory t).mpr kt)
      (fun X hX => key_stage_bound T hd ((ha X).mp hX))
    exact ⟨S,fun X => (hS X).trans (ha X)⟩

theorem quotient_globalChoice_of_representation
    (g : Core.Classes K d)
    (h : ∀ X Y : QuotientSets T hd,
      TwoSortedSetAxioms.ClassRelation ((C T).quotientModel hd) g X Y ↔ KeyLess T hd X Y) :
    ((C T).quotientModel hd).GlobalChoice :=
  (keyOrderOfRepresentation T hd g h).globalChoice ((C T).quotient_axioms hd) (fun _ => trivial)
/-- A paired definition selecting the ordered-pair codes of the canonical
comparison gives a represented order, hence Global Choice. -/
theorem keyLess_represented
    (f : Formula) (v : Nat → D)
    (onlyCodes : ∀ q, M.toLanguageStructure.Atom q →
      f.realize M (assign v 0 q) → ∃ hv : Valid M q, K.IsGraphCode d ⟨q,hv⟩)
    (spec : ∀ q (hq : K.IsGraphCode d q),
      f.realize M (assign v 0 q.val) ↔
        ∃ X Y : QuotientSets T hd,
          ((C T).quotientModel hd).OrderedPair ((C T).mkSet hd q hq) X Y ∧ KeyLess T hd X Y) :
    ∃ G : Core.Classes K d, ∀ X Y : QuotientSets T hd,
      TwoSortedSetAxioms.ClassRelation ((C T).quotientModel hd) G X Y ↔ KeyLess T hd X Y := by
  let N := (C T).quotientModel hd
  let A := (C T).quotient_axioms hd
  obtain ⟨G,hG⟩ := class_of_paired_selection T.toBaseTheory hd f v onlyCodes (by
    intro q r h
    obtain ⟨a,b,c,e,f',g,hq,hr,hrel⟩ := h
    have Hq : K.IsGraphCode d q := ⟨a,b,c,hq⟩
    have Hr : K.IsGraphCode d r := ⟨e,f',g,hr⟩
    rw [spec q Hq, spec r Hr, ((C T).mkSet_eq_iff hd Hq Hr).mpr
      ⟨a,b,c,e,f',g,hq,hr,hrel⟩])
  refine ⟨G,fun X Y => ?_⟩
  constructor
  · rintro ⟨p,hp,hpG⟩
    change N.OrderedPair p X Y at hp
    obtain ⟨q,hq,rfl⟩ := (C T).readCode_surj hd .set p
    obtain ⟨X',Y',he,hlt⟩ := (spec q hq).mp ((hG q hq).mp hpG)
    obtain ⟨rfl,rfl⟩ := A.orderedPair_coordinates hp he
    exact hlt
  · intro hlt
    obtain ⟨p,hp⟩ := A.orderedPair_exists X Y
    obtain ⟨q,hq,rfl⟩ := (C T).readCode_surj hd .set p
    exact ⟨(C T).mkSet hd q hq,hp,(hG q hq).mpr ((spec q hq).mpr ⟨X,Y,hp,hlt⟩)⟩

end Mereology.Paired.PrivateLimit.QuotientOrder
