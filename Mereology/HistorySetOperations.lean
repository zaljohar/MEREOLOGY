import Mereology.HistoryClassBridge

namespace Mereology
open OrdinalStages

universe u v
variable {I : Type u} {U Cl : Type v} {N : TwoSortedModel U Cl} {O : OrdinalFrame I}

namespace TwoSortedModel

/-- A unary predicate given by a formula with set and class parameters. -/
def DefinableUnary (N : TwoSortedModel U Cl) (p : U → Prop) : Prop :=
  ∃ Γ, ∃ f : ClassFormula (.set :: Γ), ∃ v : N.Valuation Γ,
    ∀ x, f.holds N (v.push (s := .set) x) ↔ p x

/-- A binary predicate given by a formula with set and class parameters. -/
def DefinableBinary (N : TwoSortedModel U Cl) (p : U → U → Prop) : Prop :=
  ∃ Γ, ∃ f : ClassFormula (.set :: .set :: Γ), ∃ v : N.Valuation Γ,
    ∀ x y, f.holds N ((v.push (s := .set) y).push (s := .set) x) ↔ p x y

end TwoSortedModel

namespace TwoSortedSetAxioms

variable (T : TwoSortedSetAxioms N)
include T

theorem separate_definable (b : U) (p : U → Prop) (hp : N.DefinableUnary p) :
    ∃ c, ∀ x, N.mem x c ↔ N.mem x b ∧ p x := by
  obtain ⟨Γ,f,v,he⟩ := hp
  obtain ⟨c,hc⟩ := T.separation f v b
  exact ⟨c,fun x => (hc x).trans (and_congr Iff.rfl (he x))⟩

theorem image_definable (b : U) (p : U → U → Prop) (hp : N.DefinableBinary p)
    (total : ∀ x, N.mem x b → ∃! y, p x y) :
    ∃ c, ∀ y, N.mem y c ↔ ∃ x, N.mem x b ∧ p x y := by
  obtain ⟨Γ,f,v,he⟩ := hp
  obtain ⟨c,hc⟩ := T.replacement f v b (by
    intro x hx
    obtain ⟨y,hy,_⟩ := total x hx
    exact ⟨y,(he x y).mpr hy⟩) (by
    intro x y z hx hy hz
    obtain ⟨w,hw,hu⟩ := total x hx
    exact (hu y ((he x y).mp hy)).trans (hu z ((he x z).mp hz)).symm)
  exact ⟨c,fun y => (hc y).trans ⟨fun ⟨x,hx,h⟩ => ⟨x,hx,(he x y).mp h⟩,
    fun ⟨x,hx,h⟩ => ⟨x,hx,(he x y).mpr h⟩⟩⟩

end TwoSortedSetAxioms

/-- A coding of grade/payload pairs in the ambient set sort. The
definability witnesses state exactly which first- and two-sorted
instances the set-operations construction uses. -/
structure HistoryEncoding (V : OrdinalPresentation N O) where
  encode : PotentialLabel I U → U
  injective : ∀ {a b}, encode a = encode b → a = b
  surjective : ∀ x, ∃ q, encode q = x
  fixedPayload : ∀ p, N.DefinableBinary (fun x y =>
    ∃ j, x = V.ord j ∧ y = encode (j,p))
  fixedGrade : ∀ i, N.DefinableBinary (fun x y => y = encode (i,x))
  payloadProjection : N.DefinableBinary (fun x y =>
    ∃ q, x = encode q ∧ y = q.2)
  beforeFilter : ∀ i, N.DefinableUnary (fun x =>
    ∃ q, x = encode q ∧ O.lt q.1 i)
  atFilter : ∀ i, N.DefinableUnary (fun x =>
    ∃ q, x = encode q ∧ q.1 = i)
  cofinalFilter : ∀ i, N.DefinableUnary (fun x => ∃ q, x = encode q ∧
    ∀ j, O.lt j i → ∃ r, N.mem (encode r) q.2 ∧ O.lt j r.1 ∧ O.lt r.1 i)

namespace HistoryEncoding

variable {V : OrdinalPresentation N O} (E : HistoryEncoding V)
variable (T : TwoSortedSetAxioms N)

private theorem ord_injective {i j : I} (h : V.ord i = V.ord j) : i = j := by
  rcases O.trichotomy i j with e | e | e
  · have h' : N.mem (V.ord i) (V.ord i) := by
      have he := (V.mem_ord i j).mpr e
      rwa [h] at he ⊢
    exact (O.irrefl i ((V.mem_ord i i).mp h')).elim
  · exact e
  · have h' : N.mem (V.ord i) (V.ord i) := h.symm ▸ (V.mem_ord j i).mpr e
    exact (O.irrefl i ((V.mem_ord i i).mp h')).elim

include T

private theorem emptyProfiles (p : U) (i : I) :
    ∃ b, ∀ q : PotentialLabel I U,
      N.mem (E.encode q) b ↔ O.lt q.1 i ∧ q.2 = p := by
  have total (x : U) (hx : N.mem x (V.ord i)) :
      ∃! y, ∃ j, x = V.ord j ∧ y = E.encode (j,p) := by
    obtain ⟨k,rfl⟩ := V.ord_members i x hx
    refine ⟨E.encode (k,p),⟨k,rfl,rfl⟩,?_⟩
    rintro y ⟨j,hj,rfl⟩
    rw [ord_injective hj]
  obtain ⟨b,hb⟩ := T.image_definable (V.ord i) _ (E.fixedPayload p) total
  refine ⟨b,fun q => (hb (E.encode q)).trans ?_⟩
  constructor
  · rintro ⟨x,hx,j,rfl,he⟩
    have e := E.injective he
    exact ⟨(congrArg Prod.fst e).symm ▸ (V.mem_ord j i).mp hx,congrArg Prod.snd e⟩
  · rintro ⟨h,ep⟩
    exact ⟨V.ord q.1,(V.mem_ord q.1 i).mpr h,q.1,rfl,congrArg E.encode (Prod.ext rfl ep)⟩

/-- Derives the payload-code operations from ordinary set axioms and
the ambient coding, including the set of empty profiles below a grade. -/
noncomputable def payloadCodes : PayloadCodes I U O where
  mem q p := N.mem (E.encode q) p
  ext := fun h => T.extensionality _ _ (fun x => by
    obtain ⟨q,rfl⟩ := E.surjective x
    exact h q)
  empty := Classical.choose T.empty
  mem_empty q := Classical.choose_spec T.empty (E.encode q)
  single q := Classical.choose (T.pairing (E.encode q) (E.encode q))
  mem_single a b := by
    refine (Classical.choose_spec (T.pairing (E.encode b) (E.encode b)) _).trans ?_
    exact ⟨fun h => E.injective (h.elim id id),fun h => Or.inl (congrArg E.encode h)⟩
  pair q r := Classical.choose (T.pairing (E.encode q) (E.encode r))
  mem_pair a b c := by
    exact (Classical.choose_spec (T.pairing (E.encode b) (E.encode c)) _).trans
      (or_congr ⟨E.injective,congrArg E.encode⟩ ⟨E.injective,congrArg E.encode⟩)
  emptyProfilesBelow i := Classical.choose (E.emptyProfiles T (Classical.choose T.empty) i)
  mem_emptyProfilesBelow q i :=
    Classical.choose_spec (E.emptyProfiles T (Classical.choose T.empty) i) q

private theorem gradePower (i : I) (a : U) :
    ∃ b, ∀ q : PotentialLabel I U, N.mem (E.encode q) b ↔
      q.1 = i ∧ (∀ r : PotentialLabel I U, N.mem (E.encode r) q.2 → N.mem (E.encode r) a) := by
  obtain ⟨z,hz⟩ := T.power a
  have total (x : U) (_ : N.mem x z) : ∃! y, y = E.encode (i,x) :=
    ⟨_,rfl,fun _ h => h⟩
  obtain ⟨b,hb⟩ := T.image_definable z _ (E.fixedGrade i) total
  refine ⟨b,fun q => (hb (E.encode q)).trans ?_⟩
  constructor
  · rintro ⟨p,hp,he⟩
    have e := E.injective he
    have es : q.2 = p := congrArg Prod.snd e
    exact ⟨congrArg Prod.fst e,fun r hr =>
      (hz p).mp hp (E.encode r) (es ▸ hr)⟩
  · rintro ⟨e,h⟩
    refine ⟨q.2,(hz _).mpr ?_,congrArg E.encode (Prod.ext e rfl)⟩
    intro x hx
    obtain ⟨r,rfl⟩ := E.surjective x
    exact h r hx

private theorem filterCofinal (i : I) (a : U) :
    ∃ b, ∀ q, (E.payloadCodes T).mem q b ↔
      (E.payloadCodes T).mem q a ∧ (E.payloadCodes T).StrictlyCofinal q.2 i := by
  obtain ⟨b,hb⟩ := T.separate_definable a _ (E.cofinalFilter i)
  refine ⟨b,fun q => ?_⟩
  change N.mem (E.encode q) b ↔ N.mem (E.encode q) a ∧ (E.payloadCodes T).StrictlyCofinal q.2 i
  apply (hb (E.encode q)).trans
  refine and_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨r,e,h⟩
    exact E.injective e ▸ h
  · intro h
    exact ⟨q,rfl,h⟩

private theorem insertCode (a : PotentialLabel I U) (b : U) :
    ∃ c, ∀ q : PotentialLabel I U, N.mem (E.encode q) c ↔ q = a ∨ N.mem (E.encode q) b := by
  obtain ⟨s,hs⟩ := T.pairing (E.encode a) (E.encode a)
  obtain ⟨t,ht⟩ := T.pairing s b
  obtain ⟨c,hc⟩ := T.union t
  refine ⟨c,fun q => (hc (E.encode q)).trans ?_⟩
  constructor
  · rintro ⟨x,hx,hq⟩
    rcases (ht x).mp hx with rfl | rfl
    · exact Or.inl (E.injective (((hs _).mp hq).elim id id))
    · exact Or.inr hq
  · rintro (rfl | hq)
    · exact ⟨s,(ht s).mpr (Or.inl rfl),(hs (E.encode q)).mpr (Or.inl rfl)⟩
    · exact ⟨b,(ht b).mpr (Or.inr rfl),hq⟩

private theorem image (history : U) (P : PotentialLabel I U → Prop)
    (hP : N.DefinableUnary (fun x => ∃ q, x = E.encode q ∧ P q)) :
    ∃ b, ∀ q : PotentialLabel I U, N.mem (E.encode q) b ↔
      ∃ a : PotentialLabel I U, P a ∧ N.mem (E.encode a) history ∧ N.mem (E.encode q) a.2 := by
  obtain ⟨s,hs⟩ := T.separate_definable history _ hP
  have total (x : U) (_ : N.mem x s) : ∃! y, ∃ q, x = E.encode q ∧ y = q.2 := by
    obtain ⟨q,rfl⟩ := E.surjective x
    refine ⟨q.2,⟨q,rfl,rfl⟩,?_⟩
    rintro y ⟨q',h,rfl⟩
    exact (congrArg Prod.snd (E.injective h)).symm
  obtain ⟨t,ht⟩ := T.image_definable s _ E.payloadProjection total
  obtain ⟨b,hb⟩ := T.union t
  refine ⟨b,fun q => (hb (E.encode q)).trans ?_⟩
  constructor
  · rintro ⟨p,hp,hq⟩
    obtain ⟨x,hx,a,rfl,rfl⟩ := (ht p).mp hp
    obtain ⟨ha,r,e,hr⟩ := (hs (E.encode a)).mp hx
    exact ⟨a,(E.injective e).symm ▸ hr,ha,hq⟩
  · rintro ⟨a,ha,hm,hq⟩
    have hx := (hs (E.encode a)).mpr ⟨hm,a,rfl,ha⟩
    exact ⟨a.2,(ht a.2).mpr ⟨E.encode a,hx,a,rfl,rfl⟩,hq⟩

/-- The history algebra obtained by applying Power Set, Separation,
Replacement, Pairing and Union in the ambient set sort. -/
noncomputable def historyAlgebra : HistoryAlgebra (E.payloadCodes T) where
  gradePower i a := Classical.choose (E.gradePower T i a)
  mem_gradePower i a q := Classical.choose_spec (E.gradePower T i a) q
  filterCofinal i a := Classical.choose (E.filterCofinal T i a)
  mem_filterCofinal i a q := Classical.choose_spec (E.filterCofinal T i a) q
  insert a b := Classical.choose (E.insertCode T a b)
  mem_insert q a b := Classical.choose_spec (E.insertCode T a b) q
  imageBefore i h := Classical.choose (E.image T h (fun q => O.lt q.1 i) (E.beforeFilter i))
  mem_imageBefore i h q := by
    have spec := Classical.choose_spec (E.image T h (fun q => O.lt q.1 i) (E.beforeFilter i)) q
    exact spec.trans ⟨fun ⟨⟨j,p⟩,hj,hp,hq⟩ => ⟨j,p,hj,hp,hq⟩,
      fun ⟨j,p,hj,hp,hq⟩ => ⟨(j,p),hj,hp,hq⟩⟩
  imageAt i h := Classical.choose (E.image T h (fun q => q.1 = i) (E.atFilter i))
  mem_imageAt i h q := by
    have spec := Classical.choose_spec (E.image T h (fun q => q.1 = i) (E.atFilter i)) q
    refine spec.trans ⟨?_,?_⟩
    · rintro ⟨⟨j,p⟩,hj,hp,hq⟩
      exact ⟨p,(show j = i from hj) ▸ hp,hq⟩
    · exact fun ⟨p,hp,hq⟩ => ⟨(i,p),rfl,hp,hq⟩

end HistoryEncoding
end Mereology
