import Mereology.MarkerGraphRealization
import Mereology.GradedValues

namespace Mereology

open LanguageStructure OrdinalStages ClassTemplate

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
local notation "v5" => Variable.succ v4
local notation "v6" => Variable.succ v5
local notation "v7" => Variable.succ v6
local notation "v8" => Variable.succ v7

namespace RepresentedProfiles

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3000000

local notation "A" => (aggregates T E H K)
local notation "D" => Aggregate T E H
local notation "Met" => (A).structureOf
local notation "mk" => (A).marker
local notation "lab" => (fun a => (A).single (Sum.inr a))
local notation "gv" => GradedValues.value T E H K

def labelClass : ClassTemplate N [.set,.class] :=
  (((labelToken T E H K).at2 v1 v0).conj (singleton v0 v2)).ex .set

theorem labelClass_correct (x : U) (c : Cl) :
    (labelClass T E H K).holds (val2 N (s := .set) (t := .class) x c) ↔
      ∃ a : Label H, x = E.encode a.val ∧ c = (lab a).val := by
  simp only [labelClass,holds_ex,holds_conj,holds_at2,holds_singleton,
    val2,TwoSortedModel.Valuation.push,TwoSortedModel.domain]
  constructor
  · rintro ⟨p,hp,hc⟩
    obtain ⟨a,rfl,rfl⟩ := (labelToken_correct T E H K x p).mp hp
    exact ⟨a,rfl,T.classExtensionality _ _ fun q => (hc q).trans
      ((single_spec T E H (.inr a) q).symm)⟩
  · rintro ⟨a,rfl,rfl⟩
    exact ⟨_,(labelToken_correct T E H K _ _).mpr ⟨a,rfl,rfl⟩,
      single_spec T E H (.inr a)⟩

theorem canonical_label_graph (B : CodedStages H) (core : Core (Met)) {d : Aggregate T E H}
    (hd : (Met).Empty d) (G : DefinableOrdinalEnumeration N) (i : N.Ordinal) :
    ∃ f : D,
      (∀ a : Label H, N.mem a.val.1.val (T.ordinalSucc i).val →
        ∃ q, (Met).Edge f (lab a) q) ∧
      (∀ (a : Label H) (q : D), (Met).Edge f (lab a) q →
        CodeValue T E H K core hd q (gv a)) := by
  let L := B.earlier (T.ordinalSucc i)
  have earlier (a : Label H) : N.mem (E.encode a.val) L ↔
      N.mem a.val.1.val (T.ordinalSucc i).val := by
    exact (B.mem_earlier _ a.val).trans ⟨And.left,fun h => ⟨h,a.property⟩⟩
  let F := GradedValues.solution T E H K
  obtain ⟨b,hb⟩ := T.classReplacement F L (by
    intro x hx
    obtain ⟨p,rfl⟩ := E.surjective x
    let a : Label H := ⟨p,((B.mem_earlier _ p).mp hx).2⟩
    exact ⟨gv a,(GradedValues.solution_iff T E H K a _).mpr rfl⟩) (by
    intro x y z hx hy hz
    obtain ⟨p,rfl⟩ := E.surjective x
    let a : Label H := ⟨p,((B.mem_earlier _ p).mp hx).2⟩
    exact ((GradedValues.solution_iff T E H K a _).mp hy).trans
      ((GradedValues.solution_iff T E H K a _).mp hz).symm)
  obtain ⟨c,hc,ht⟩ := AmbientTransitive.exists_transitive_container T b
  let I := enumerationIndex G c
  have this (x : U) : I.value (G.index x) = x := G.value_index x
  let j := G.index b
  obtain ⟨P,_,carrier,arrows,hval⟩ := graph_realization T E H K I core hd ht j ((this b).symm ▸ hc)
  have in_base (a : Label H) (ha : N.mem (E.encode a.val) L) :
      N.mem (I.value (G.index (gv a))) c := by
    rw [this]
    exact ht _ _ ((hb _).mpr ⟨_,ha,(GradedValues.solution_iff T E H K a _).mpr rfl⟩) hc
  have inside (a : Label H) (ha : N.mem (E.encode a.val) L) :
      (Met).AtomicPart (mk (G.index (gv a))) P.carrier :=
    (carrier _).mpr ⟨G.index (gv a),rfl,in_base a ha⟩
  obtain ⟨q0,hq0⟩ := core.graph_name_exists hd P.correct.1
  obtain ⟨_,ca',ce,p,hca',hce,hp,_⟩ := hq0
  -- The name p for the carrier and arrow aggregates is independent of the root.
  let body : ClassTemplate N [.set,.set,.set,.class,.set,.class,.class,.class,.class] :=
    (((labelClass T E H K).at2 v2 v7).conj ((mapSpec v5 v2 v1).conj (.atom (.setMem v2 v4)))).conj
      ((((G.formula.ambientBinary N).at2 v0 v1).conj ((markerClass T E).at2 v0 v3)).conj
        (compound T E H K v6 v3 v8))
  let template : ClassTemplate N [.class,.class] :=
    ((((((body.ex .set).ex .set).ex .set).ex .class).fix (s := .set) L).fix (s := .class) F).fix (s := .class) p.val
  have base (x y : Cl) :
      template.holds (val2 N (s := .class) (t := .class) x y) ↔
        ∃ (k : U) (z raw : U) (r : Cl),
          (labelClass T E H K).holds (val2 N (s := .set) (t := .class) raw x) ∧
          (TwoSortedSetAxioms.ClassRelation N F raw z ∧ N.mem raw L) ∧
          ((G.formula.ambientBinary N).holds (val2 N (s := .set) (t := .set) k z) ∧
            (markerClass T E).holds (val2 N (s := .set) (t := .class) k r)) ∧
          (compound T E H K v6 v3 v8).holds
            (((((((((TwoSortedModel.noParams.push (s := .class) y).push (s := .class) x).push
              (s := .class) p.val).push (s := .class) F).push (s := .set) L).push (s := .class) r).push
              (s := .set) raw).push (s := .set) z).push (s := .set) k) := by
    simp only [template,body,holds_fix,holds_ex,holds_conj,holds_at2,holds_mapSpec,holds_atom,
      ClassFormula.holds,val2,TwoSortedModel.Valuation.push]
    constructor
    · rintro ⟨r,raw,z,k,⟨h1,h2⟩,⟨h3,h4⟩,h5⟩
      exact ⟨k,z,raw,r,h1,h2,⟨h3,h4⟩,h5⟩
    · rintro ⟨k,z,raw,r,h1,h2,⟨h3,h4⟩,h5⟩
      exact ⟨r,raw,z,k,⟨h1,h2⟩,⟨h3,h4⟩,h5⟩
  have fiber (a : Label H) (q : D) :
      template.holds (val2 N (s := .class) (t := .class) (lab a).val q.val) ↔
        N.mem (E.encode a.val) L ∧ (Met).PairName p (mk (G.index (gv a))) q := by
    refine (base _ _).trans ⟨?_,?_⟩
    · rintro ⟨k,z,raw,r,hl,⟨hf,hm⟩,⟨he,hr⟩,hp'⟩
      obtain ⟨b,rfl,eb⟩ := (labelClass_correct T E H K raw _).mp hl
      have eb' : a = b := Sum.inr.inj ((A).single_injective (Subtype.ext eb))
      subst b
      have ez := (GradedValues.solution_iff T E H K a z).mp hf
      subst z
      obtain ⟨j,rfl,rfl⟩ := (markerClass_correct T E H K _ _).mp hr
      have ej := (G.holds_index j (gv a)).mp ((G.formula.ambientBinary_correct _ _).mp he)
      subst j
      exact ⟨hm,(compound_correct T E H K v6 v3 v8 _ p _ q rfl rfl rfl).mp hp'⟩
    · rintro ⟨ha,hq⟩
      let j := G.index (gv a)
      exact ⟨j.val,gv a,E.encode a.val,(mk j).val,
        (labelClass_correct T E H K _ _).mpr ⟨a,rfl,rfl⟩,
        ⟨(GradedValues.solution_iff T E H K a _).mpr rfl,ha⟩,
        ⟨(G.formula.ambientBinary_correct _ _).mpr ((G.holds_index j (gv a)).mpr rfl),
          (markerClass_correct T E H K _ _).mpr ⟨j,rfl,rfl⟩⟩,
        (compound_correct T E H K v6 v3 v8 _ p _ q rfl rfl rfl).mpr hq⟩
  obtain ⟨f,_,_,hf⟩ := represented_relation T E H K core hd template
  refine ⟨f,?_,?_⟩
  · intro a ha
    have hp' := (earlier a).mpr ha
    obtain ⟨q,hq,_⟩ := core.pair_name_exists (core.pair_name_atom hp) ((A).atom_single _)
    exact ⟨q,(hf ..).mpr ⟨(A).atom_single _,core.pair_name_atom hq,(fiber a q).mpr ⟨hp',hq⟩⟩⟩
  · intro a q h
    obtain ⟨ha,hq⟩ := (fiber a q).mp ((hf ..).mp h).2.2
    let j := G.index (gv a)
    let Q := P.reroot T E H K (mk j) (inside a ha)
    have v := hval j (in_base a ha)
    rw [this] at v
    exact ⟨Q,⟨Q.correct.1,ca',ce,p,hca',hce,hp,hq⟩,j,rfl,v⟩

end
end RepresentedProfiles
end Mereology
