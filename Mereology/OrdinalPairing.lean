import Mereology.ClassOrderTypes

namespace Mereology

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4
local notation "v6" => Variable.succ v5
local notation "v7" => Variable.succ v6

namespace AmbientOrdinalPairing

noncomputable section

include T

private abbrev LT (x y : N.Ordinal) := N.mem x.val y.val
private abbrev LE (x y : N.Ordinal) := x = y ∨ LT x y

omit T in
private theorem trans_le {x y z : N.Ordinal} (h : LE x y) (k : LE y z) : LE x z :=
  h.elim (fun e => e.symm ▸ k) (fun h' => k.elim (fun e => Or.inr (e ▸ h'))
    (fun k' => Or.inr (z.property.1 _ _ h' k')))

private def maximum (a b : N.Ordinal) : N.Ordinal := by
  classical
  exact if LT a b then b else a

private theorem maximum_choices (a b : N.Ordinal) :
    (LT a b ∧ maximum a b = b) ∨ (LE b a ∧ maximum a b = a) := by
  classical
  unfold maximum
  split
  · exact Or.inl ⟨‹_›,rfl⟩
  · rename_i h
    rcases T.ordinalFrame.trichotomy a b with ha | he | hb
    · exact (h ha).elim
    · exact Or.inr ⟨Or.inl he.symm,rfl⟩
    · exact Or.inr ⟨Or.inr hb,rfl⟩

private theorem le_max (a b : N.Ordinal) : LE a (maximum a b) ∧ LE b (maximum a b) := by
  rcases maximum_choices T a b with ⟨h,e⟩ | ⟨h,e⟩
  · rw [e]
    exact ⟨Or.inr h,Or.inl rfl⟩
  · rw [e]
    exact ⟨Or.inl rfl,h⟩

private def lex (m a b n c d : N.Ordinal) : Prop :=
  LT m n ∨ m = n ∧ (LT a c ∨ a = c ∧ LT b d)

private theorem lex_irrefl (m a b : N.Ordinal) : ¬ lex m a b m a b := by
  rintro (h | ⟨_,h | ⟨_,h⟩⟩)
  · exact T.mem_irrefl _ h
  · exact T.mem_irrefl _ h
  · exact T.mem_irrefl _ h

omit T in
private theorem lex_trans {m a b n c d o e f : N.Ordinal}
    (h : lex m a b n c d) (k : lex n c d o e f) : lex m a b o e f := by
  rcases h with h | ⟨rfl,h⟩
  · rcases k with k | ⟨rfl,_⟩
    · exact Or.inl (o.property.1 _ _ h k)
    · exact Or.inl h
  · rcases k with k | ⟨rfl,k⟩
    · exact Or.inl k
    · refine Or.inr ⟨rfl,?_⟩
      rcases h with h | ⟨rfl,h⟩ <;> rcases k with k | ⟨rfl,k⟩
      · exact Or.inl (e.property.1 _ _ h k)
      · exact Or.inl h
      · exact Or.inl k
      · exact Or.inr ⟨rfl,f.property.1 _ _ h k⟩

private theorem lex_total (m a b n c d : N.Ordinal) :
    lex m a b n c d ∨ (m = n ∧ a = c ∧ b = d) ∨ lex n c d m a b := by
  rcases T.ordinalFrame.trichotomy m n with h | rfl | h
  · exact Or.inl (Or.inl h)
  · rcases T.ordinalFrame.trichotomy a c with h | rfl | h
    · exact Or.inl (Or.inr ⟨rfl,Or.inl h⟩)
    · rcases T.ordinalFrame.trichotomy b d with h | rfl | h
      · exact Or.inl (Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩)
      · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,Or.inr ⟨rfl,h⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,Or.inl h⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private def key (p : U) (m a b : N.Ordinal) : Prop :=
  N.OrderedPair p a.val b.val ∧ m = maximum a b

private theorem key_unique {p : U} {m a b n c d : N.Ordinal}
    (h : key p m a b) (k : key p n c d) : m = n ∧ a = c ∧ b = d := by
  obtain ⟨e,f⟩ := T.orderedPair_coordinates h.1 k.1
  have ea : a = c := Subtype.ext e
  have eb : b = d := Subtype.ext f
  exact ⟨h.2.trans ((ea ▸ eb ▸ k.2).symm),ea,eb⟩

private def domain (p : U) : Prop := ∃ m a b : N.Ordinal, key p m a b

private def less (p q : U) : Prop :=
  ∃ m a b n c d : N.Ordinal, key p m a b ∧ key q n c d ∧ lex m a b n c d

private def ltSpec (a b : Variable .set Γ) : ClassTemplate N Γ :=
  .atom (.setMem a b)

private def eqSpec (a b : Variable .set Γ) : ClassTemplate N Γ :=
  .atom (.setEq a b)

private def ordSpec (a : Variable .set Γ) : ClassTemplate N Γ :=
  .atom (.ordinalSpec a)

omit T in
@[simp] private theorem holds_ltSpec (a b : Variable .set Γ) (v : N.Valuation Γ) :
    (ltSpec a b).holds v ↔ N.mem (v .set a) (v .set b) := ClassTemplate.holds_atom ..
omit T in
@[simp] private theorem holds_eqSpec (a b : Variable .set Γ) (v : N.Valuation Γ) :
    (eqSpec a b).holds v ↔ v .set a = v .set b := ClassTemplate.holds_atom ..
omit T in
@[simp] private theorem holds_ordSpec (a : Variable .set Γ) (v : N.Valuation Γ) :
    (ordSpec a).holds v ↔ N.OrdinalSet (v .set a) :=
  (ClassTemplate.holds_atom ..).trans (ClassFormula.holds_ordinalSpec ..)

private def lexSpec (m a b n c d : Variable .set Γ) : ClassTemplate N Γ :=
  (ltSpec m n).disj ((eqSpec m n).conj
    ((ltSpec a c).disj ((eqSpec a c).conj (ltSpec b d))))

private def keySpec : ClassTemplate N [.set,.set,.set,.set] :=
  ((ordSpec v2).conj (ordSpec v3)).conj
    ((ClassTemplate.pair v0 v2 v3).conj
      (((ltSpec v2 v3).conj (eqSpec v1 v3)).disj
        (((ltSpec v2 v3).neg).conj (eqSpec v1 v2))))

omit T in
private theorem keySpec_correct (p m a b : U) :
    (keySpec (N := N)).holds (ClassTemplate.val4 N (s := .set) (t := .set)
      (k := .set) (l := .set) p m a b) ↔
      ∃ i j k : N.Ordinal, m = i.val ∧ a = j.val ∧ b = k.val ∧ key p i j k := by
  classical
  simp only [keySpec,ClassTemplate.holds_conj,ClassTemplate.holds_disj,ClassTemplate.holds_neg,
    holds_ordSpec,ClassTemplate.holds_pair,holds_ltSpec,holds_eqSpec,
    ClassTemplate.val4,TwoSortedModel.Valuation.push]
  constructor
  · rintro ⟨⟨ha,hb⟩,hp,h | h⟩
    · exact ⟨⟨b,hb⟩,⟨a,ha⟩,⟨b,hb⟩,h.2,rfl,rfl,hp,by simp only [maximum,if_pos h.1]⟩
    · exact ⟨⟨a,ha⟩,⟨a,ha⟩,⟨b,hb⟩,h.2,rfl,rfl,hp,by simp only [maximum,if_neg h.1]⟩
  · rintro ⟨i,j,k,rfl,rfl,rfl,hp,e⟩
    refine ⟨⟨j.property,k.property⟩,hp,?_⟩
    unfold maximum at e
    split at e
    · exact Or.inl ⟨‹_›,congrArg Subtype.val e⟩
    · exact Or.inr ⟨‹_›,congrArg Subtype.val e⟩

private def lessSpec : ClassTemplate N [.set,.set] :=
  let body : ClassTemplate N [.set,.set,.set,.set,.set,.set,.set,.set] :=
    (keySpec.at4 v6 v5 v4 v3).conj ((keySpec.at4 v7 v2 v1 v0).conj (lexSpec v5 v4 v3 v2 v1 v0))
  (((((body.ex .set).ex .set).ex .set).ex .set).ex .set).ex .set

omit T in
private theorem lessSpec_correct (p q : U) :
    (lessSpec (N := N)).holds (ClassTemplate.val2 N (s := .set) (t := .set) p q) ↔ less (N := N) p q := by
  simp only [lessSpec,ClassTemplate.holds_ex,ClassTemplate.holds_conj,ClassTemplate.holds_at4,
    ClassTemplate.val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain,lexSpec,
    ClassTemplate.holds_disj,holds_ltSpec,holds_eqSpec]
  constructor
  · rintro ⟨m,a,b,n,c,d,hp,hq,h⟩
    obtain ⟨m',a',b',rfl,rfl,rfl,hp'⟩ := keySpec_correct p m a b |>.mp hp
    obtain ⟨n',c',d',rfl,rfl,rfl,hq'⟩ := keySpec_correct q n c d |>.mp hq
    exact ⟨m',a',b',n',c',d',hp',hq',h.imp id fun ⟨hm,h⟩ =>
      ⟨Subtype.ext hm,h.imp id fun ⟨ha,hb⟩ => ⟨Subtype.ext ha,hb⟩⟩⟩
  · rintro ⟨m,a,b,n,c,d,hp,hq,h⟩
    exact ⟨m.val,a.val,b.val,n.val,c.val,d.val,
      (keySpec_correct ..).mpr ⟨m,a,b,rfl,rfl,rfl,hp⟩,
      (keySpec_correct ..).mpr ⟨n,c,d,rfl,rfl,rfl,hq⟩,
      h.imp id fun ⟨hm,h⟩ => ⟨congrArg Subtype.val hm,
        h.imp id fun ⟨ha,hb⟩ => ⟨congrArg Subtype.val ha,hb⟩⟩⟩

private theorem leastProjection (c : Cl) (p : ClassTemplate N [.set,.set])
    (hex : ∃ i : N.Ordinal, ∃ z, N.inClass z c ∧
      p.holds (ClassTemplate.val2 N (s := .set) (t := .set) z i.val)) :
    ∃ i : N.Ordinal, (∃ z, N.inClass z c ∧
      p.holds (ClassTemplate.val2 N (s := .set) (t := .set) z i.val)) ∧
      ∀ j : N.Ordinal, (∃ z, N.inClass z c ∧
        p.holds (ClassTemplate.val2 N (s := .set) (t := .set) z j.val)) → j ≠ i → LT i j := by
  let f : ClassTemplate N [.set] :=
    (((ClassTemplate.atom (.classMem v0 v1)).conj (p.at2 v0 v2)).ex .set).fix (s := .class) c
  obtain ⟨r,hr⟩ := ClassTemplate.comprehension T f
  have h (i : N.Ordinal) : N.inClass i.val r ↔ ∃ z, N.inClass z c ∧
      p.holds (ClassTemplate.val2 N (s := .set) (t := .set) z i.val) := by
    rw [hr]
    simp only [f,ClassTemplate.holds_fix,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
      ClassTemplate.holds_atom,ClassFormula.holds,ClassTemplate.holds_at2,ClassTemplate.val2,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  exact T.ordinalPresentation.predicate_least T hex ⟨r,h⟩

private theorem least (c : Cl) (hex : ∃ p, domain (N := N) p ∧ N.inClass p c) :
    ∃ p, domain (N := N) p ∧ N.inClass p c ∧ ∀ q, domain (N := N) q → N.inClass q c → q ≠ p → less (N := N) p q := by
  let first : ClassTemplate N [.set,.set] :=
    ((keySpec.at4 v2 v3 v1 v0).ex .set).ex .set
  have first_correct (m : N.Ordinal) (p : U) :
      first.holds (ClassTemplate.val2 N (s := .set) (t := .set) p m.val) ↔
        ∃ a b, key p m a b := by
    simp only [first,ClassTemplate.holds_ex,ClassTemplate.holds_at4,ClassTemplate.val2,
      TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨a,b,h⟩
      obtain ⟨m',a',b',e,_,_,h⟩ := (keySpec_correct p m.val a b).mp h
      exact ⟨a',b',(Subtype.ext e : m = m').symm ▸ h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨a.val,b.val,(keySpec_correct ..).mpr ⟨m,a,b,rfl,rfl,rfl,h⟩⟩
  obtain ⟨p,⟨m,a,b,hp⟩,hc⟩ := hex
  obtain ⟨k,⟨p',hc',hp'⟩,hk⟩ := leastProjection T c first
    ⟨m,p,hc,(first_correct m p).mpr ⟨a,b,hp⟩⟩
  obtain ⟨a',b',hp'⟩ := (first_correct k p').mp hp'
  let second : ClassTemplate N [.set,.set] :=
    ((keySpec.at4 v2 v1 v3 v0).ex .set).fix (s := .set) k.val
  have second_correct (a : N.Ordinal) (p : U) :
      second.holds (ClassTemplate.val2 N (s := .set) (t := .set) p a.val) ↔
        ∃ b, key p k a b := by
    simp only [second,ClassTemplate.holds_fix,ClassTemplate.holds_ex,ClassTemplate.holds_at4,
      ClassTemplate.val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨b,h⟩
      obtain ⟨m',a',b',e₁,e₂,_,h⟩ := (keySpec_correct p k.val a.val b).mp h
      exact ⟨b',(Subtype.ext e₁ : k = m').symm ▸ (Subtype.ext e₂ : a = a').symm ▸ h⟩
    · rintro ⟨b,h⟩
      exact ⟨b.val,(keySpec_correct ..).mpr ⟨k,a,b,rfl,rfl,rfl,h⟩⟩
  obtain ⟨u,⟨p'',hc'',hp''⟩,hu⟩ := leastProjection T c second
    ⟨a',p',hc',(second_correct a' p').mpr ⟨b',hp'⟩⟩
  obtain ⟨b'',hp''⟩ := (second_correct u p'').mp hp''
  let third : ClassTemplate N [.set,.set] :=
    ((keySpec.at4 v2 v0 v1 v3).fix (s := .set) k.val).fix (s := .set) u.val
  have third_correct (b : N.Ordinal) (p : U) :
      third.holds (ClassTemplate.val2 N (s := .set) (t := .set) p b.val) ↔ key p k u b := by
    simp only [third,ClassTemplate.holds_fix,ClassTemplate.holds_at4,ClassTemplate.val2,
      TwoSortedModel.Valuation.push]
    constructor
    · intro h
      obtain ⟨m',a',b',e₁,e₂,e₃,h⟩ := (keySpec_correct p k.val u.val b.val).mp h
      exact (Subtype.ext e₁ : k = m').symm ▸ (Subtype.ext e₂ : u = a').symm ▸
        (Subtype.ext e₃ : b = b').symm ▸ h
    · intro h
      exact (keySpec_correct ..).mpr ⟨k,u,b,rfl,rfl,rfl,h⟩
  obtain ⟨v,⟨w,hw,hkw⟩,hv⟩ := leastProjection T c third
    ⟨b'',p'',hc'',(third_correct b'' p'').mpr hp''⟩
  have hwk := (third_correct v w).mp hkw
  refine ⟨w,⟨k,u,v,hwk⟩,hw,?_⟩
  rintro q ⟨j,s,t,hq⟩ hcq hn
  refine ⟨k,u,v,j,s,t,hwk,hq,?_⟩
  by_cases em : j = k
  · subst j
    refine Or.inr ⟨rfl,?_⟩
    by_cases ea : s = u
    · subst s
      refine Or.inr ⟨rfl,hv t ⟨q,hcq,(third_correct t q).mpr hq⟩ ?_⟩
      intro e
      subst t
      exact hn (T.orderedPair_unique hq.1 hwk.1)
    · exact Or.inl (hu s ⟨q,hcq,(second_correct s q).mpr ⟨t,hq⟩⟩ ea)
  · exact Or.inl (hk j ⟨q,hcq,(first_correct j q).mpr ⟨s,t,hq⟩⟩ em)

private theorem segment (p : U) (hp : domain (N := N) p) : ∃ s, ∀ q, N.mem q s ↔ less (N := N) q p := by
  obtain ⟨m,a,b,hp⟩ := hp
  let k := T.ordinalSucc m
  obtain ⟨px,hpx⟩ := T.power k.val
  obtain ⟨pxx,hpxx⟩ := T.power px
  let f : ClassTemplate N [.set] := (lessSpec.at2 v1 v0).fix (s := .set) p
  obtain ⟨s,hs⟩ := T.separate_definable pxx _ (RepresentedCoding.unary_of_template f (fun q => less (N := N) q p)
    (fun q => by simp only [f,ClassTemplate.holds_fix,ClassTemplate.holds_at2,
      ClassTemplate.val1,TwoSortedModel.Valuation.push]; exact lessSpec_correct q p))
  refine ⟨s,fun q => (hs q).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨n,c,d,m',a',b',hq,hp',hl⟩ := h
  obtain ⟨rfl,_,_⟩ := key_unique T hp hp'
  have hnm : LE n m := hl.elim Or.inr (fun h => Or.inl h.1)
  have enc : N.mem c.val k.val :=
    (T.ordinalSucc_spec m _).mpr ((trans_le (hq.2 ▸ (le_max T c d).1) hnm).elim (fun e => Or.inr (congrArg Subtype.val e)) Or.inl)
  have end' : N.mem d.val k.val :=
    (T.ordinalSucc_spec m _).mpr ((trans_le (hq.2 ▸ (le_max T c d).2) hnm).elim (fun e => Or.inr (congrArg Subtype.val e)) Or.inl)
  apply (hpxx q).mpr
  intro z hz
  apply (hpx z).mpr
  intro x hx
  rcases (hq.1 z).mp hz with hs | hp
  · exact ((hs x).mp hx).symm ▸ enc
  · rcases (hp x).mp hx with e | e
    · exact e.symm ▸ enc
    · exact e.symm ▸ end'

private def order : SetLikeClassOrder N where
  domain := domain
  lt := less
  spec := lessSpec
  spec_correct := lessSpec_correct
  endpoints := by
    rintro p q ⟨m,a,b,n,c,d,hp,hq,_⟩
    exact ⟨⟨m,a,b,hp⟩,⟨n,c,d,hq⟩⟩
  irrefl := by
    rintro p ⟨m,a,b,n,c,d,hp,hq,h⟩
    obtain ⟨rfl,rfl,rfl⟩ := key_unique T hp hq
    exact lex_irrefl T m a b h
  trans := by
    rintro p q r ⟨m,a,b,n,c,d,hp,hq,h⟩ ⟨n',c',d',o,e,f,hq',hr,k⟩
    obtain ⟨rfl,rfl,rfl⟩ := key_unique T hq hq'
    exact ⟨m,a,b,o,e,f,hp,hr,lex_trans h k⟩
  total := by
    rintro p q ⟨m,a,b,hp⟩ ⟨n,c,d,hq⟩
    rcases lex_total T m a b n c d with h | ⟨rfl,rfl,rfl⟩ | h
    · exact Or.inl ⟨m,a,b,n,c,d,hp,hq,h⟩
    · exact Or.inr (Or.inl (T.orderedPair_unique hp.1 hq.1))
    · exact Or.inr (Or.inr ⟨n,c,d,m,a,b,hq,hp,h⟩)
  least := least T
  segment := segment T

private theorem key_orderedPair (a b : N.Ordinal) :
    key (T.orderedPair a.val b.val) (maximum a b) a b :=
  ⟨T.orderedPair_spec a.val b.val,rfl⟩

def pair (a b : N.Ordinal) : N.Ordinal :=
  ((order T).hasType T (T.orderedPair a.val b.val)
    ⟨maximum a b,a,b,key_orderedPair T a b⟩).choose

private theorem pair_type (a b : N.Ordinal) :
    (order T).HasType (T.orderedPair a.val b.val) (pair T a b) :=
  ((order T).hasType T (T.orderedPair a.val b.val)
    ⟨maximum a b,a,b,key_orderedPair T a b⟩).choose_spec

theorem pair_injective {a b c d : N.Ordinal} (e : pair T a b = pair T c d) :
    a = c ∧ b = d := by
  have h₁ := key_orderedPair T a b
  have h₂ := key_orderedPair T c d
  rcases (order T).total (show domain (N := N) _ from ⟨_,_,_,h₁⟩) (show domain (N := N) _ from ⟨_,_,_,h₂⟩) with h | p | h
  · exact (T.mem_irrefl _ (e ▸ (order T).type_increasing T h (pair_type T a b) (pair_type T c d))).elim
  · obtain ⟨x,y⟩ := T.orderedPair_coordinates h₁.1 (p.symm ▸ h₂.1)
    exact ⟨Subtype.ext x,Subtype.ext y⟩
  · exact (T.mem_irrefl _ (e ▸ (order T).type_increasing T h (pair_type T c d) (pair_type T a b))).elim

def graph : ClassTemplate N [.set,.set,.set] :=
  ((ordSpec v0).conj (ordSpec v1)).conj
    (((ClassTemplate.pair v0 v1 v2).conj ((order T).ordinalTypeSpec.at2 v0 v3)).ex .set)

theorem graph_correct (a b c : U) :
    (graph T).holds (ClassTemplate.val3 N (s := .set) (t := .set) (k := .set) a b c) ↔
      ∃ i j : N.Ordinal, a = i.val ∧ b = j.val ∧ c = (pair T i j).val := by
  simp only [graph,ClassTemplate.holds_ex,ClassTemplate.holds_conj,holds_ordSpec,
    ClassTemplate.holds_pair,ClassTemplate.holds_at2,ClassTemplate.val3,TwoSortedModel.Valuation.push,
    TwoSortedModel.domain]
  constructor
  · rintro ⟨⟨ha,hb⟩,p,hp,ht⟩
    let i : N.Ordinal := ⟨a,ha⟩
    let j : N.Ordinal := ⟨b,hb⟩
    have ep := T.orderedPair_unique hp (T.orderedPair_spec a b)
    obtain ⟨k,ec,hk⟩ := ((order T).ordinalTypeSpec_correct p c).mp ht
    exact ⟨i,j,rfl,rfl,ec.trans (congrArg Subtype.val
      ((order T).type_unique T (ep ▸ hk) (pair_type T i j)))⟩
  · rintro ⟨i,j,rfl,rfl,rfl⟩
    exact ⟨⟨i.property,j.property⟩,T.orderedPair i.val j.val,T.orderedPair_spec i.val j.val,
      ((order T).ordinalTypeSpec_correct _ _).mpr ⟨pair T i j,rfl,pair_type T i j⟩⟩

private theorem maximum_zero (a : N.Ordinal) : maximum a T.ordinalFrame.zero = a := by
  have h : ¬ LT a T.ordinalFrame.zero := T.ordinalFrame.zero_least a
  exact if_neg h

private theorem pair_zero_mono {a b : N.Ordinal} (h : LT a b) :
    LT (pair T a T.ordinalFrame.zero) (pair T b T.ordinalFrame.zero) := by
  let z := T.ordinalFrame.zero
  apply (order T).type_increasing T _ (pair_type T a z) (pair_type T b z)
  exact ⟨a,a,z,b,b,z,⟨T.orderedPair_spec _ _,(maximum_zero T a).symm⟩,
    ⟨T.orderedPair_spec _ _,(maximum_zero T b).symm⟩,Or.inl h⟩

private theorem pair_zero_bound (a : N.Ordinal) : LE a (pair T a T.ordinalFrame.zero) := by
  classical
  let z := T.ordinalFrame.zero
  let f : ClassTemplate N [.set] :=
    ((((graph T).at3 v2 v1 v0).conj (ltSpec v0 v2)).ex .set).fix (s := .set) z.val
  obtain ⟨c,hc⟩ := ClassTemplate.comprehension T f
  have h (i : N.Ordinal) : N.inClass i.val c ↔ LT (pair T i z) i := by
    rw [hc]
    simp only [f,ClassTemplate.holds_fix,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
      ClassTemplate.holds_at3,holds_ltSpec,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨x,hx,hxi⟩
      obtain ⟨j,k,ej,ek,ex⟩ := (graph_correct T i.val z.val x).mp hx
      rw [← (Subtype.ext ej : i = j),← (Subtype.ext ek : z = k)] at ex
      change N.mem (pair T i z).val i.val
      rw [← ex]
      exact hxi
    · intro h
      exact ⟨(pair T i z).val,(graph_correct T _ _ _).mpr ⟨i,z,rfl,rfl,rfl⟩,h⟩
  rcases T.ordinalFrame.trichotomy a (pair T a z) with hl | he | hn
  · exact Or.inr hl
  · exact Or.inl he
  · obtain ⟨i,hi,hm⟩ := T.ordinalPresentation.predicate_least T (p := fun i => LT (pair T i z) i) ⟨a,hn⟩ ⟨c,h⟩
    have earlier := pair_zero_mono T hi
    exact (T.mem_asymm hi (hm _ earlier (fun e => T.mem_irrefl _ (e ▸ hi)))).elim

/-- The maximum-first enumeration assigns every pair an ordinal at
least as large as its first coordinate. -/
theorem left_bound (a b : N.Ordinal) : LE a (pair T a b) := by
  let z := T.ordinalFrame.zero
  apply trans_le (pair_zero_bound T a)
  rcases T.ordinalFrame.zero_min b with hb | hb
  · exact Or.inl (hb ▸ rfl)
  · have h : less (N := N) (T.orderedPair a.val z.val) (T.orderedPair a.val b.val) := by
      refine ⟨a,a,z,maximum a b,a,b,⟨T.orderedPair_spec _ _,(maximum_zero T a).symm⟩,
        key_orderedPair T a b,?_⟩
      rcases maximum_choices T a b with ⟨e,em⟩ | ⟨_,em⟩
      · exact Or.inl (em.symm ▸ e)
      · exact Or.inr ⟨em.symm,Or.inr ⟨rfl,hb⟩⟩
    exact Or.inr ((order T).type_increasing T h (pair_type T a z) (pair_type T a b))

theorem surjective (i : N.Ordinal) : ∃ a b, pair T a b = i := by
  let z := T.ordinalFrame.zero
  rcases pair_zero_bound T i with h | h
  · exact ⟨i,z,h.symm⟩
  · obtain ⟨p,hp,ht⟩ := (order T).type_initial (pair_type T i z) h
    obtain ⟨m,a,b,hkey⟩ := ((order T).endpoints hp).1
    have ep := T.orderedPair_unique hkey.1 (T.orderedPair_spec a.val b.val)
    exact ⟨a,b,(order T).type_unique T (pair_type T a b) (ep ▸ ht)⟩

private theorem maximum_eq_left {a b : N.Ordinal} (h : LE b a) : maximum a b = a :=
  if_neg (h.elim (fun e => e ▸ T.ordinalFrame.irrefl _) T.ordinalFrame.asymm)

private theorem maximum_zero_left (a : N.Ordinal) : maximum T.ordinalFrame.zero a = a := by
  rcases maximum_choices T T.ordinalFrame.zero a with h | h
  · exact h.2
  · exact h.2.trans ((h.1.resolve_right (T.ordinalFrame.zero_least a)).symm)

private theorem pair_zero_left_mono {a b : N.Ordinal} (h : LT a b) :
    LT (pair T T.ordinalFrame.zero a) (pair T T.ordinalFrame.zero b) := by
  let z := T.ordinalFrame.zero
  apply (order T).type_increasing T _ (pair_type T z a) (pair_type T z b)
  exact ⟨a,z,a,b,z,b,⟨T.orderedPair_spec _ _,(maximum_zero_left T a).symm⟩,
    ⟨T.orderedPair_spec _ _,(maximum_zero_left T b).symm⟩,Or.inl h⟩

private theorem pair_zero_left_bound (a : N.Ordinal) : LE a (pair T T.ordinalFrame.zero a) := by
  classical
  let z := T.ordinalFrame.zero
  let f : ClassTemplate N [.set] :=
    ((((graph T).at3 v1 v2 v0).conj (ltSpec v0 v2)).ex .set).fix (s := .set) z.val
  obtain ⟨c,hc⟩ := ClassTemplate.comprehension T f
  have h (i : N.Ordinal) : N.inClass i.val c ↔ LT (pair T z i) i := by
    rw [hc]
    simp only [f,ClassTemplate.holds_fix,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
      ClassTemplate.holds_at3,holds_ltSpec,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
    constructor
    · rintro ⟨x,hx,hxi⟩
      obtain ⟨j,k,ej,ek,ex⟩ := (graph_correct T z.val i.val x).mp hx
      rw [← (Subtype.ext ej : z = j),← (Subtype.ext ek : i = k)] at ex
      change N.mem (pair T z i).val i.val
      rw [← ex]
      exact hxi
    · intro hi
      exact ⟨(pair T z i).val,(graph_correct T _ _ _).mpr ⟨z,i,rfl,rfl,rfl⟩,hi⟩
  rcases T.ordinalFrame.trichotomy a (pair T z a) with hl | he | hn
  · exact Or.inr hl
  · exact Or.inl he
  · obtain ⟨i,hi,hm⟩ := T.ordinalPresentation.predicate_least T (p := fun i => LT (pair T z i) i)
      ⟨a,hn⟩ ⟨c,h⟩
    have earlier := pair_zero_left_mono T hi
    exact (T.mem_asymm hi (hm _ earlier (fun e => T.mem_irrefl _ (e ▸ hi)))).elim

/-- The rank of an ordered pair also bounds its second coordinate. -/
theorem right_bound (a b : N.Ordinal) : LE b (pair T a b) := by
  let z := T.ordinalFrame.zero
  apply trans_le (pair_zero_left_bound T b)
  rcases T.ordinalFrame.zero_min a with ha | ha
  · exact Or.inl (ha ▸ rfl)
  · have h : less (N := N) (T.orderedPair z.val b.val) (T.orderedPair a.val b.val) := by
      refine ⟨b,z,b,maximum a b,a,b,⟨T.orderedPair_spec _ _,(maximum_zero_left T b).symm⟩,
        key_orderedPair T a b,?_⟩
      rcases (le_max T a b).2 with e | e
      · exact Or.inr ⟨e,Or.inl ha⟩
      · exact Or.inl e
    exact Or.inr ((order T).type_increasing T h (pair_type T z b) (pair_type T a b))

private theorem pair_with_limit {k w : N.Ordinal} (hkw : LT w k)
    (hw : T.ordinalFrame.IsLimit w) : T.ordinalFrame.IsLimit (pair T k w) := by
  let z := T.ordinalFrame.zero
  have hzw : LT z w := by
    rcases T.ordinalFrame.zero_min w with e | h
    · exact (T.ordinalFrame.limit_not_zero hw e).elim
    · exact h
  have earlier (v : N.Ordinal) (hv : LT v w) : LT (pair T k v) (pair T k w) := by
    apply (order T).type_increasing T _ (pair_type T k v) (pair_type T k w)
    exact ⟨k,k,v,k,k,w,⟨T.orderedPair_spec _ _,
      (maximum_eq_left T (Or.inr (T.ordinalFrame.trans hv hkw))).symm⟩,
      ⟨T.orderedPair_spec _ _,(maximum_eq_left T (Or.inr hkw)).symm⟩,
      Or.inr ⟨rfl,Or.inr ⟨rfl,hv⟩⟩⟩
  refine ⟨⟨pair T k z,earlier z hzw⟩,?_⟩
  intro i hi
  obtain ⟨p,hp,ht⟩ := (order T).type_initial (pair_type T k w) hi
  obtain ⟨m,a,b,n,c,d,hp',hs,hl⟩ := hp
  have target : key (T.orderedPair k.val w.val) k k w :=
    ⟨T.orderedPair_spec _ _,(maximum_eq_left T (Or.inr hkw)).symm⟩
  obtain ⟨en,ec,ed⟩ := key_unique T hs target
  rw [en,ec,ed] at hl
  have ep := T.orderedPair_unique hp'.1 (T.orderedPair_spec a.val b.val)
  have ei := (order T).type_unique T (ep ▸ ht) (pair_type T a b)
  have row (v : N.Ordinal) (hv : LE v k) :
      key (T.orderedPair k.val v.val) k k v :=
    ⟨T.orderedPair_spec _ _,(maximum_eq_left T hv).symm⟩
  have intermediate (v : N.Ordinal) (hv : LT v w) (hle : lex m a b k k v) :
      LT i (pair T k v) ∧ LT (pair T k v) (pair T k w) := by
    have hh : less (N := N) (T.orderedPair a.val b.val) (T.orderedPair k.val v.val) :=
      ⟨m,a,b,k,k,v,ep ▸ hp',row v (Or.inr (T.ordinalFrame.trans hv hkw)),hle⟩
    exact ⟨ei.symm ▸ (order T).type_increasing T hh (pair_type T a b) (pair_type T k v),
      earlier v hv⟩
  rcases hl with h | ⟨em,h | ⟨ea,h⟩⟩
  · exact ⟨pair T k z,intermediate z hzw (Or.inl h)⟩
  · exact ⟨pair T k z,intermediate z hzw (Or.inr ⟨em,Or.inl h⟩)⟩
  · obtain ⟨v,hbv,hvw⟩ := hw.2 b h
    exact ⟨pair T k v,intermediate v hvw (Or.inr ⟨em,Or.inr ⟨ea,hbv⟩⟩)⟩

private def spreadIndex (i : N.Ordinal) : N.Ordinal :=
  T.ordinalSucc (pair T i T.ordinalFrame.firstLimit)

/-- A represented injective allocation of ordinal indices to strictly
larger nonzero limit ordinals. -/
def limitSpread (i : N.Ordinal) : N.Ordinal :=
  pair T (spreadIndex T i) T.ordinalFrame.firstLimit

theorem limitSpread_injective : Function.Injective (limitSpread T) := by
  intro i j h
  exact (pair_injective T (T.ordinalFrame.succ_injective (pair_injective T h).1)).1

theorem limitSpread_above (i : N.Ordinal) : T.ordinalFrame.lt i (limitSpread T i) := by
  have h : T.ordinalFrame.lt i (spreadIndex T i) :=
    (T.ordinalFrame.below_succ ..).mpr (left_bound T i T.ordinalFrame.firstLimit)
  change LT i (pair T (spreadIndex T i) T.ordinalFrame.firstLimit)
  exact (left_bound T (spreadIndex T i) T.ordinalFrame.firstLimit).elim
    (fun e => e ▸ h) (T.ordinalFrame.trans h)

theorem limitSpread_limit (i : N.Ordinal) : T.ordinalFrame.IsLimit (limitSpread T i) :=
  pair_with_limit T ((T.ordinalFrame.below_succ ..).mpr
    (right_bound T i T.ordinalFrame.firstLimit)) T.ordinalFrame.firstLimit_limit

def limitSpreadGraph : ClassTemplate N [.set,.set] :=
  let body : ClassTemplate N [.set,.set,.set,.set,.set] :=
    ((graph T).at3 v3 v2 v1).conj
      ((ClassTemplate.atom (.successorSpec v1 v0)).conj ((graph T).at3 v0 v2 v4))
  (((body.ex .set).ex .set)).fix (s := .set) T.ordinalFrame.firstLimit.val

theorem limitSpreadGraph_correct (a b : U) :
    (limitSpreadGraph T).holds (ClassTemplate.val2 N (s := .set) (t := .set) a b) ↔
      ∃ i : N.Ordinal, a = i.val ∧ b = (limitSpread T i).val := by
  simp only [limitSpreadGraph,ClassTemplate.holds_fix,ClassTemplate.holds_ex,ClassTemplate.holds_conj,
    ClassTemplate.holds_at3,ClassTemplate.holds_atom,
    ClassTemplate.val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨x,y,hax,hxy,hyb⟩
    obtain ⟨i,j,rfl,ej,rfl⟩ := (graph_correct T _ _ _).mp hax
    have e : T.ordinalFrame.firstLimit = j := Subtype.ext ej
    subst j
    obtain ⟨k,l,ey,el,eb⟩ := (graph_correct T _ _ _).mp hyb
    have e : T.ordinalFrame.firstLimit = l := Subtype.ext el
    subst l
    have hk : k = spreadIndex T i := Subtype.ext
      (ey.symm.trans (T.successorSet_unique hxy (T.ordinalSucc_spec _)))
    exact ⟨i,rfl,eb.trans (congrArg (fun p => (pair T p T.ordinalFrame.firstLimit).val) hk)⟩
  · rintro ⟨i,rfl,rfl⟩
    let w := T.ordinalFrame.firstLimit
    exact ⟨(pair T i w).val,(spreadIndex T i).val,
      (graph_correct T _ _ _).mpr ⟨i,w,rfl,rfl,rfl⟩,
      T.ordinalSucc_spec _,(graph_correct T _ _ _).mpr ⟨spreadIndex T i,w,rfl,rfl,rfl⟩⟩

end

end AmbientOrdinalPairing
end Mereology
