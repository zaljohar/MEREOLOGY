import Mereology.OpenAmbient

namespace Mereology

open LanguageStructure OrdinalStages

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable (T : TwoSortedSetAxioms N) (E : RepresentedCoding (N := N))
variable {S : PrivateStages U T.ordinalFrame} (H : Hierarchy ((E.historyEncoding T).payloadCodes T) S)
variable (K : RepresentedProfiles.Admission T E H)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3

namespace LanguageStructure

def MarkerGraph (M : LanguageStructure D) (d a e r : D) : Prop :=
  M.Graph d a e r ∧ ∀ t, M.AtomicPart t a → M.Empty t

def IsMarkerCode (M : LanguageStructure D) (d q : D) : Prop :=
  ∃ a e r, M.GraphName d a e r q ∧ M.MarkerGraph d a e r

def MarkerOrdinalCode (M : LanguageStructure D) (d m q : D) : Prop :=
  ∃ a e, M.GraphName d a e m q ∧
    (∀ x, M.AtomicPart x a ↔ M.Empty x ∧ (x = m ∨ M.Below x m)) ∧
    (∀ x y, M.Edge e x y ↔ M.AtomicPart x a ∧ M.AtomicPart y a ∧ M.Below y x)

end LanguageStructure

namespace RepresentedProfiles

open ClassTemplate

noncomputable section

set_option quotPrecheck false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

local notation "A" => (aggregates T E H K)
local notation "J" => (interpretation T E H K)
local notation "D" => Aggregate T E H
local notation "Met" => (A).structureOf
local notation "mk" => (A).marker
local notation "O" => T.ordinalFrame

def markerClass : ClassTemplate N [.set,.class] :=
  (((markerToken T E).at2 v1 v0).conj (singleton v0 v2)).ex .set

theorem markerClass_correct (x : U) (c : Cl) :
    (markerClass T E).holds (val2 N (s := .set) (t := .class) x c) ↔
      ∃ i : N.Ordinal, x = i.val ∧ c = (mk i).val := by
  simp only [markerClass,holds_ex,holds_conj,holds_at2,holds_singleton,
    val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨p,hp,hc⟩
    obtain ⟨i,rfl,rfl⟩ := (markerToken_correct T E H x p).mp hp
    exact ⟨i,rfl,T.classExtensionality _ _ fun q => (hc q).trans
      ((single_spec T E H (.inl i) q).symm)⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨_,(markerToken_correct T E H i.val _).mpr ⟨i,rfl,rfl⟩,
      single_spec T E H (.inl i)⟩

def markerIn (a : D) : ClassTemplate N [.set] :=
  ((((markerToken T E).at2 v2 v0).conj (.atom (.classMem v0 v1))).ex .set).fix
    (s := .class) a.val

theorem markerIn_correct (a : D) (x : U) :
    (markerIn T E H a).holds (val1 N (s := .set) x) ↔
      ∃ i : N.Ordinal, x = i.val ∧ (Met).AtomicPart (mk i) a := by
  simp only [markerIn,holds_fix,holds_ex,holds_conj,holds_at2,holds_atom,ClassFormula.holds,
    val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨p,hp,ha⟩
    obtain ⟨i,rfl,rfl⟩ := (markerToken_correct T E H x p).mp hp
    exact ⟨i,rfl,(A).atom_single _,(A).single_part.mpr ha⟩
  · rintro ⟨i,rfl,ha⟩
    exact ⟨_,(markerToken_correct T E H i.val _).mpr ⟨i,rfl,rfl⟩,(A).single_part.mp ha.2⟩

theorem marker_aggregate (p : ClassTemplate N [.set])
    (hex : ∃ i : N.Ordinal, p.holds (val1 N (s := .set) i.val)) :
    ∃ a : D, ∀ x, (Met).AtomicPart x a ↔
      ∃ i : N.Ordinal, x = mk i ∧ p.holds (val1 N (s := .set) i.val) := by
  let f : ClassTemplate N [.set] := (((markerToken T E).at2 v0 v1).conj (p.at1 v0)).ex .set
  let P (x : U) := ∃ i : N.Ordinal, x = tokenCode T E H (.inl i) ∧
    p.holds (val1 N (s := .set) i.val)
  have h (x : U) : f.holds (val1 N (s := .set) x) ↔ P x := by
    simp only [f,holds_ex,holds_conj,holds_at2,holds_at1,val1,TwoSortedModel.Valuation.push,
      TwoSortedModel.domain]
    constructor
    · rintro ⟨u,hu,hp⟩
      obtain ⟨i,rfl,rfl⟩ := (markerToken_correct T E H u x).mp hu
      exact ⟨i,rfl,hp⟩
    · rintro ⟨i,rfl,hi⟩
      exact ⟨i.val,(markerToken_correct T E H i.val _).mpr ⟨i,rfl,rfl⟩,hi⟩
  obtain ⟨i,hi⟩ := hex
  obtain ⟨a,ha⟩ := represent T E H f P h ⟨.inl i,i,rfl,hi⟩
    (fun x ⟨j,hj,_⟩ => ⟨.inl j,hj.symm⟩)
  refine ⟨a,fun x => ⟨?_,?_⟩⟩
  · intro hx
    obtain ⟨t,rfl⟩ := (A).atoms_iff.mp hx.1
    obtain ⟨j,e,hj⟩ := (ha (tokenCode T E H t)).mp ((A).single_part.mp hx.2)
    exact ⟨j,congrArg (A).single (tokenCode_injective T E H e),hj⟩
  · rintro ⟨i,rfl,hi⟩
    exact ⟨(A).atom_single _,(A).single_part.mpr
      ((ha (tokenCode T E H (.inl i))).mpr ⟨i,rfl,hi⟩)⟩

def pairFormula {D₁ : Type u} (B : LanguageStructure D₁) :
    Defined B 3 (fun v => B.PairName (v 0) (v 1) (v 2)) := by
  open_formula

def compound (a b c : Variable .class Γ) : ClassTemplate N Γ :=
  (J).openFormula (extend (.inl a) (extend (.inl b) (extend (.inl c) Fin.elim0)))
    (pairFormula (Met)).formula

theorem compound_correct (a b c : Variable .class Γ) (w : N.Valuation Γ) (x y z : D)
    (ha : w .class a = x.val) (hb : w .class b = y.val) (hc : w .class c = z.val) :
    (compound T E H K a b c).holds w ↔ (Met).PairName x y z := by
  have h (i : Fin 3) :
      ((extend (.inl a) (extend (.inl b) (extend (.inl c) Fin.elim0))) i :
        Argument N Γ .class).read w = (J).repr (extend x (extend y (extend z Fin.elim0)) i) := by
    refine Fin.cases ha (fun i => Fin.cases hb (fun j => Fin.cases hc (fun k => Fin.elim0 k) j) i) i
  exact ((J).openFormula_correct _ _ w _ h).trans ((pairFormula (Met)).correct _)

private def atomClass (c : Variable .class Γ) : ClassTemplate N Γ :=
  (((isToken T E H K).at1 v0).conj (singleton v0 c.succ)).ex .set

private theorem atomClass_correct (c : Variable .class Γ) (w : N.Valuation Γ) :
    (atomClass T E H K c).holds w ↔ ∃ a : D, a.val = w .class c ∧ (Met).Atom a := by
  simp only [atomClass,holds_ex,holds_conj,holds_at1,holds_singleton,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨p,hp,hc⟩
    obtain ⟨t,rfl⟩ := (isToken_correct T E H K p).mp hp
    refine ⟨(A).single t,T.classExtensionality _ _ fun q => (single_spec T E H t q).trans
      ?_,(A).atom_single t⟩
    exact (show N.inClass q (w .class c) ↔ q = tokenCode T E H t from hc q).symm
  · rintro ⟨a,e,ha⟩
    obtain ⟨t,rfl⟩ := (A).atoms_iff.mp ha
    exact ⟨_,(isToken_correct T E H K _).mpr ⟨t,rfl⟩,fun q => by
      change N.inClass q (w .class c) ↔ q = tokenCode T E H t
      rw [← e]
      exact single_spec T E H t q⟩

private def pairImage (p : ClassTemplate N [.class,.class]) : ClassTemplate N [.set] :=
  let inner : ClassTemplate N [.class,.class,.class,.set] :=
    ((atomClass T E H K v0).conj (atomClass T E H K v1)).conj
      ((singleton v3 v2).conj (((compound T E H K v0 v1 v2).conj (p.at2 v0 v1))))
  (((isToken T E H K).at1 v0).conj (((inner.ex .class).ex .class).ex .class))

private theorem pairImage_correct (p : ClassTemplate N [.class,.class]) (u : U) :
    (pairImage T E H K p).holds (val1 N (s := .set) u) ↔
      ∃ t x y, (Met).Atom x ∧ (Met).Atom y ∧
        (Met).PairName x y ((A).single t) ∧ u = tokenCode T E H t ∧
        p.holds (val2 N (s := .class) (t := .class) x.val y.val) := by
  simp only [pairImage,holds_conj,holds_ex,holds_at1,holds_at2,atomClass_correct,
    holds_singleton,val1,
    TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨ht,z,y,x,⟨⟨a,rfl,ha⟩,⟨b,rfl,hb⟩⟩,hs,he,hp⟩
    obtain ⟨t,rfl⟩ := (isToken_correct T E H K u).mp ht
    have ez : z = ((A).single t).val := T.classExtensionality _ _
      (fun q => (hs q).trans (single_spec T E H t q).symm)
    subst z
    exact ⟨t,a,b,ha,hb,(compound_correct T E H K v0 v1 v2 _ _ _ _ rfl rfl rfl).mp he,rfl,hp⟩
  · rintro ⟨t,a,b,ha,hb,hp,rfl,h⟩
    exact ⟨(isToken_correct T E H K _).mpr ⟨t,rfl⟩,((A).single t).val,b.val,a.val,
      ⟨⟨a,rfl,ha⟩,⟨b,rfl,hb⟩⟩,single_spec T E H t,
      (compound_correct T E H K v0 v1 v2 _ _ _ _ rfl rfl rfl).mpr hp,h⟩

/-- Encode an ambiently represented binary relation on original atoms
as a single aggregate, including the sentinel when it is empty. -/
theorem represented_relation (core : Core (Met)) {d : D} (hd : (Met).Empty d)
    (p : ClassTemplate N [.class,.class]) :
    ∃ r, (Met).AtomicPart d r ∧
      (∀ q, (Met).AtomicPart q r → q = d ∨ ∃ x y, (Met).Atom x ∧ (Met).Atom y ∧ (Met).PairName x y q ∧
        p.holds (val2 N (s := .class) (t := .class) x.val y.val)) ∧
      ∀ x y, (Met).Edge r x y ↔ (Met).Atom x ∧ (Met).Atom y ∧
        p.holds (val2 N (s := .class) (t := .class) x.val y.val) := by
  obtain ⟨s,ed⟩ := (A).atoms_iff.mp hd.1
  let f : ClassTemplate N [.set] :=
    (((ClassTemplate.atom (.setEq v1 v0)).disj ((pairImage T E H K p).at1 v1)).fix
      (s := .set) (tokenCode T E H s))
  let P (u : U) := u = tokenCode T E H s ∨
    ∃ t x y, (Met).Atom x ∧ (Met).Atom y ∧ (Met).PairName x y ((A).single t) ∧
      u = tokenCode T E H t ∧ p.holds (val2 N (s := .class) (t := .class) x.val y.val)
  have hp (u : U) : f.holds (val1 N (s := .set) u) ↔ P u := by
    simp only [f,P,holds_fix,holds_disj,holds_atom,ClassFormula.holds,holds_at1,
      ClassTemplate.val1,TwoSortedModel.Valuation.push]
    exact or_congr Iff.rfl (pairImage_correct T E H K p u)
  obtain ⟨r,hr⟩ := represent T E H f P hp ⟨s,Or.inl rfl⟩ (fun u h =>
    h.elim (fun e => ⟨s,e.symm⟩) (fun ⟨t,_,_,_,_,_,e,_⟩ => ⟨t,e.symm⟩))
  have part (q : D) (hq : (Met).AtomicPart q r) : q = d ∨ ∃ x y, (Met).Atom x ∧ (Met).Atom y ∧ (Met).PairName x y q ∧
      p.holds (val2 N (s := .class) (t := .class) x.val y.val) := by
    obtain ⟨t,rfl⟩ := (A).atoms_iff.mp hq.1
    rcases (hr (tokenCode T E H t)).mp ((A).single_part.mp hq.2) with h | ⟨b,x,y,hx,hy,he,h,hp⟩
    · exact Or.inl ((congrArg (A).single (tokenCode_injective T E H h)).trans ed.symm)
    · exact Or.inr ⟨x,y,hx,hy,(congrArg (A).single (tokenCode_injective T E H h)).symm ▸ he,hp⟩
  refine ⟨r,ed.symm ▸ (⟨(A).atom_single s,(A).single_part.mpr ((hr _).mpr (Or.inl rfl))⟩ :
    (Met).AtomicPart ((A).single s) r),part,?_⟩
  intro x y
  constructor
  · rintro ⟨q,hq,hqr⟩
    rcases part q hqr with rfl | ⟨x',y',hx,hy,h',h⟩
    · exact (Core.empty_not_pair_name hd hq).elim
    · obtain ⟨rfl,rfl⟩ := core.pair_name_injective hq h'
      exact ⟨hx,hy,h⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨q,hq,_⟩ := core.pair_name_exists hx hy
    obtain ⟨t,rfl⟩ := (A).atoms_iff.mp (core.pair_name_atom hq)
    exact ⟨_,hq,(A).atom_single _,(A).single_part.mpr
      ((hr _).mpr (Or.inr ⟨t,x,y,hx,hy,hq,rfl,h⟩))⟩

end

end RepresentedProfiles
end Mereology
