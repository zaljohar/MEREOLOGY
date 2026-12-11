import Mereology.MarkerGraphSemantics
import Mereology.AmbientTransitive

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

namespace RepresentedProfiles

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 3500000

local notation "A" => (aggregates T E H K)
local notation "D" => Aggregate T E H
local notation "Met" => (A).structureOf
local notation "mk" => (A).marker

/-- A represented, injective indexing of the elements of the base set
by source ordinals. -/
structure BaseIndex (b : U) where
  value : N.Ordinal → U
  injective : ∀ i j, value i = value j → i = j
  spec : ClassTemplate N [.set,.set]
  correct : ∀ x y : U, spec.holds (val2 N (s := .set) (t := .set) x y) ↔
    ∃ i : N.Ordinal, x = i.val ∧ y = value i ∧ N.mem y b
  covers : ∀ y, N.mem y b → ∃ i, y = value i

variable {b : U} (F : BaseIndex (N := N) b)

private theorem base_read (x y : U) :
    F.spec.holds (((TwoSortedModel.noParams (N := N)).push (s := .set) y).push (s := .set) x) ↔
      ∃ i : N.Ordinal, x = i.val ∧ y = F.value i ∧ N.mem y b := F.correct x y

private def graphCarrier : ClassTemplate N [.set] := (F.spec.at2 v1 v0).ex .set

private theorem graphCarrier_correct (i : N.Ordinal) :
    (graphCarrier F).holds (val1 N (s := .set) i.val) ↔ N.mem (F.value i) b := by
  simp only [graphCarrier,holds_ex,holds_at2,TwoSortedModel.Valuation.push,val1,base_read]
  constructor
  · rintro ⟨y,j,hij,rfl,hy⟩
    exact (Subtype.ext hij : i = j).symm ▸ hy
  · exact fun h => ⟨F.value i,i,rfl,rfl,h⟩

private def graphArrows : ClassTemplate N [.class,.class] :=
  let p : ClassTemplate N [.set,.set,.set,.set,.class,.class] :=
    (((F.spec.at2 v3 v1).conj (F.spec.at2 v2 v0)).conj (.atom (.setMem v0 v1))).conj
      (((markerClass T E).at2 v3 v4).conj ((markerClass T E).at2 v2 v5))
  (((p.ex .set).ex .set).ex .set).ex .set

private theorem graphArrows_correct (x y : Cl) :
    (graphArrows T E F).holds (val2 N (s := .class) (t := .class) x y) ↔
      ∃ i j : N.Ordinal, x = (mk i).val ∧ y = (mk j).val ∧
        N.mem (F.value i) b ∧ N.mem (F.value j) b ∧ N.mem (F.value j) (F.value i) := by
  simp only [graphArrows,holds_ex,holds_conj,holds_at2,holds_atom,ClassFormula.holds,
    val2,TwoSortedModel.Valuation.push,base_read]
  constructor
  · rintro ⟨a,c,u,v,⟨⟨⟨i,rfl,rfl,hi⟩,⟨j,rfl,rfl,hj⟩⟩,hij⟩,ha,hc⟩
    obtain ⟨k,ek,ex⟩ := (markerClass_correct T E H K i.val x).mp ha
    obtain ⟨l,el,ey⟩ := (markerClass_correct T E H K j.val y).mp hc
    have ei : i = k := Subtype.ext ek
    have ej : j = l := Subtype.ext el
    subst k
    subst l
    exact ⟨i,j,ex,ey,hi,hj,hij⟩
  · rintro ⟨i,j,ex,ey,hi,hj,hij⟩
    exact ⟨i.val,j.val,F.value i,F.value j,⟨⟨⟨i,rfl,rfl,hi⟩,⟨j,rfl,rfl,hj⟩⟩,hij⟩,
      (markerClass_correct T E H K i.val x).mpr ⟨i,rfl,ex⟩,
      (markerClass_correct T E H K j.val y).mpr ⟨j,rfl,ey⟩⟩

theorem graph_realization (core : Core (Met)) {d : Aggregate T E H}
    (hd : (Met).Empty d) (trans : ∀ x y, N.mem x y → N.mem y b → N.mem x b)
    (i : N.Ordinal) (hi : N.mem (F.value i) b) :
    ∃ P : MarkerPresentation T E H K d,
      P.root = mk i ∧
      (∀ x, (Met).AtomicPart x P.carrier ↔ ∃ j : N.Ordinal, x = mk j ∧ N.mem (F.value j) b) ∧
      (∀ x y, (Met).Edge P.arrows x y ↔ ∃ j k : N.Ordinal, x = mk j ∧ y = mk k ∧
        N.mem (F.value j) b ∧ N.mem (F.value k) b ∧ N.mem (F.value k) (F.value j)) ∧
      (∀ k : N.Ordinal, N.mem (F.value k) b → (P.recursor T E H K core hd).Value k.val (F.value k)) := by
  obtain ⟨a,ha⟩ := marker_aggregate T E H K (graphCarrier F)
    ⟨i,(graphCarrier_correct F i).mpr hi⟩
  have ha' (x : D) := (ha x).trans (exists_congr fun j => and_congr Iff.rfl (graphCarrier_correct F j))
  have ob (j : N.Ordinal) :
      (Met).AtomicPart (mk j) a ↔ N.mem (F.value j) b := by
    refine (ha' _).trans ⟨?_,fun h => ⟨j,rfl,h⟩⟩
    rintro ⟨k,e,h⟩
    have eq : j = k := Sum.inl.inj ((A).single_injective e)
    exact eq.symm ▸ h
  obtain ⟨e,he₀,he₁,he₂⟩ := represented_relation T E H K core hd (graphArrows T E F)
  have edge (x y : D) :
      (Met).Edge e x y ↔ ∃ j k : N.Ordinal, x = mk j ∧ y = mk k ∧
        N.mem (F.value j) b ∧ N.mem (F.value k) b ∧ N.mem (F.value k) (F.value j) := by
    constructor
    · intro h
      obtain ⟨j,k,hj,hk,ha,hb,hm⟩ :=
        (graphArrows_correct T E H K F x.val y.val).mp ((he₂ x y).mp h).2.2
      exact ⟨j,k,Subtype.ext hj,Subtype.ext hk,ha,hb,hm⟩
    · rintro ⟨j,k,rfl,rfl,hj,hk,hm⟩
      exact (he₂ _ _).mpr ⟨(A).atom_single _,(A).atom_single _,
        (graphArrows_correct T E H K F _ _).mpr ⟨j,k,rfl,rfl,hj,hk,hm⟩⟩
  have hrel : (Met).RelationOn d a a e := by
    refine ⟨he₀,?_⟩
    intro q hq
    rcases he₁ q hq with h | ⟨x,y,_,_,hxy,h⟩
    · exact Or.inl h
    · obtain ⟨j,k,hj,hk,hj',hk',_⟩ := (graphArrows_correct T E H K F _ _).mp h
      exact Or.inr ⟨x,y,(ha' x).mpr ⟨j,Subtype.ext hj,hj'⟩,
        (ha' y).mpr ⟨k,Subtype.ext hk,hk'⟩,hxy⟩
  have total (x : U) (hx : N.mem x b) :
      ∃! y, F.spec.holds (val2 N (s := .set) (t := .set) y x) := by
    obtain ⟨j,rfl⟩ := F.covers x hx
    refine ⟨j.val,(F.correct ..).mpr ⟨j,rfl,rfl,hx⟩,?_⟩
    intro y hy
    obtain ⟨k,rfl,hk,_⟩ := (F.correct ..).mp hy
    exact congrArg Subtype.val (F.injective _ _ hk.symm)
  let f := F.spec.at2 (Γ := [.set,.set]) v1 v0
  have f_correct (x y : U) : f.holds (val2 N (s := .set) (t := .set) x y) ↔
      F.spec.holds (val2 N (s := .set) (t := .set) y x) := by
    simp only [f,holds_at2,val2,TwoSortedModel.Valuation.push]
  obtain ⟨z,hz⟩ := T.image_definable b _ f.binarySet
    (fun x hx => by
      obtain ⟨y,hy,hu⟩ := total x hx
      exact ⟨y,(f_correct x y).mpr hy,fun z hz => hu z ((f_correct x z).mp hz)⟩)
  obtain ⟨j,hj⟩ := T.ordinalPresentation.bounded_set T T.ordinalPresentation_complete z (by
    intro y hy
    obtain ⟨x,_,h⟩ := (hz y).mp hy
    obtain ⟨k,eq,_,_⟩ := (F.correct ..).mp ((f_correct ..).mp h)
    exact ⟨k,eq⟩)
  have hbound : (Met).Bounded a (mk j) := by
    intro x hx
    obtain ⟨k,rfl,hk⟩ := (ha' x).mp hx
    exact ⟨mk k,Or.inl ⟨(A).empty_marker k,rfl⟩,(A).below_iff.mpr
      (hj k ((hz k.val).mpr ⟨F.value k,hk,(f_correct ..).mpr ((F.correct ..).mpr ⟨k,rfl,rfl,hk⟩)⟩))⟩
  have minimum (r : D) (hr : (Met).part r a) : ∃ x, (Met).AtomicPart x r ∧
      ∀ y, (Met).AtomicPart y r → ¬ (Met).Edge e x y := by
    let h : ClassTemplate N [.set] :=
      (((F.spec.at2 v0 v1).conj ((markerIn T E H r).at1 v0)).ex .set)
    have h_correct (x : U) :
        h.holds (val1 N (s := .set) x) ↔
          ∃ k : N.Ordinal, x = F.value k ∧ N.mem x b ∧ (Met).AtomicPart (mk k) r := by
      simp only [h,holds_ex,holds_conj,holds_at2,holds_at1,val1,TwoSortedModel.Valuation.push,
        base_read]
      constructor
      · rintro ⟨u,⟨k,rfl,hk,hb⟩,hr⟩
        obtain ⟨l,eq,hl⟩ := (markerIn_correct T E H K r k.val).mp hr
        exact ⟨k,hk,hb,(Subtype.ext eq : k = l).symm ▸ hl⟩
      · rintro ⟨k,hk,hb,hr⟩
        exact ⟨k.val,⟨k,rfl,hk,hb⟩,(markerIn_correct T E H K r _).mpr ⟨k,rfl,hr⟩⟩
    obtain ⟨c,hc⟩ := T.separate_definable b _ h.unary
    have hr' (x : D) (hx : (Met).AtomicPart x r) := (ha' x).mp ⟨hx.1,core.partTrans hx.2 hr⟩
    obtain ⟨x,hx⟩ := core.atomicity r
    obtain ⟨k,rfl,hk⟩ := hr' x hx
    obtain ⟨y,hy,hymin⟩ := T.foundation c
      ⟨F.value k,(hc _).mpr ⟨hk,(h_correct _).mpr ⟨k,rfl,hk,hx⟩⟩⟩
    obtain ⟨l,rfl,hl,hlr⟩ := (h_correct _).mp ((hc _).mp hy).2
    refine ⟨mk l,hlr,?_⟩
    intro w hw hew
    obtain ⟨n,m,eq,rfl,_,hm,hmn⟩ := (edge _ _).mp hew
    have el : l = n := Sum.inl.inj ((A).single_injective eq)
    subst n
    exact hymin _ ((hc _).mpr ⟨hm,(h_correct _).mpr ⟨m,rfl,hm,hw⟩⟩) hmn
  let P : MarkerPresentation T E H K d :=
    ⟨a,e,mk i,⟨⟨(ob i).mpr hi,⟨mk j,(A).empty_marker j,hbound⟩,hrel,minimum⟩,by
      intro x hx
      obtain ⟨k,rfl,_⟩ := (ha' x).mp hx
      exact (A).empty_marker k⟩⟩
  obtain ⟨c,hc⟩ := binary_comprehension T F.spec
  have good : (P.recursor T E H K core hd).Good c := by
    intro x y h
    obtain ⟨k,rfl,rfl,hk⟩ := (F.correct ..).mp ((hc ..).mp h)
    have kern (l : N.Ordinal) : (P.recursor T E H K core hd).Child l.val k.val ↔
        N.mem (F.value l) b ∧ N.mem (F.value l) (F.value k) := by
      refine (P.child_iff T E H K core hd l k).trans ((edge _ _).trans ⟨?_,?_⟩)
      · rintro ⟨p,q,ep,eq,_,hq,hqp⟩
        have ep' : k = p := Sum.inl.inj ((A).single_injective ep)
        have eq' : l = q := Sum.inl.inj ((A).single_injective eq)
        exact ep'.symm ▸ eq'.symm ▸ ⟨hq,hqp⟩
      · exact fun h => ⟨k,l,rfl,rfl,hk,h⟩
    have ch (u : U) (hu : (P.recursor T E H K core hd).Child u k.val) :
        ∃ l : N.Ordinal, u = l.val ∧ N.mem (F.value l) b ∧ N.mem (F.value l) (F.value k) := by
      obtain ⟨l,p,rfl,_,_⟩ := (graphChild_correct T E H K e u k.val).mp hu
      exact ⟨l,rfl,(kern l).mp hu⟩
    refine ⟨(P.node_iff T E H K core hd k).mpr ((ob k).mpr hk),?_,F.value k,?_,rfl⟩
    · intro u hu
      obtain ⟨l,rfl,hl,_⟩ := ch u hu
      exact ⟨F.value l,(hc ..).mpr ((F.correct ..).mpr ⟨l,rfl,rfl,hl⟩)⟩
    · intro w
      constructor
      · intro hw
        have hb := trans _ _ hw hk
        obtain ⟨l,rfl⟩ := F.covers w hb
        exact ⟨l.val,(kern l).mpr ⟨hb,hw⟩,(hc ..).mpr ((F.correct ..).mpr ⟨l,rfl,rfl,hb⟩)⟩
      · rintro ⟨u,hu,huw⟩
        obtain ⟨l,rfl,_,hl⟩ := ch u hu
        obtain ⟨m,eq,rfl,_⟩ := (F.correct ..).mp ((hc ..).mp huw)
        exact (Subtype.ext eq : l = m) ▸ hl
  exact ⟨P,rfl,ha',edge,fun k hk => ⟨c,good,(hc ..).mpr ((F.correct ..).mpr ⟨k,rfl,rfl,hk⟩)⟩⟩

def enumerationIndex (G : DefinableOrdinalEnumeration N) (b : U) : BaseIndex (N := N) b where
  value := G.value
  injective i j h := by rw [← G.index_value i, ← G.index_value j, h]
  spec := (((G.formula.ambientBinary N).at2 v1 v2).conj
    ((.atom ((ClassFormula.ordinalSpec v1).conj (.setMem v2 v0))) : ClassTemplate N [.set,.set,.set])).fix (s := .set) b
  correct x y := by
    simp only [holds_fix,holds_conj,holds_at2,holds_atom,ClassFormula.holds,val2,
      TwoSortedModel.Valuation.push,ClassFormula.holds_ordinalSpec]
    constructor
    · rintro ⟨h,hx,hb⟩
      let i : N.Ordinal := ⟨x,hx⟩
      exact ⟨i,rfl,(G.holds_value i y).mp ((G.formula.ambientBinary_correct x y).mp h),hb⟩
    · rintro ⟨i,rfl,rfl,hb⟩
      exact ⟨(G.formula.ambientBinary_correct i.val (G.value i)).mpr ((G.holds_value i _).mpr rfl),i.property,hb⟩
  covers y _ := ⟨G.index y,(G.value_index y).symm⟩

theorem code_value_surjective (core : Core (Met)) {d : Aggregate T E H}
    (hd : (Met).Empty d) (G : DefinableOrdinalEnumeration N) (x : U) :
    ∃ q, CodeValue T E H K core hd q x := by
  obtain ⟨b,hb,ht⟩ := AmbientTransitive.exists_transitive_container T x
  let F := enumerationIndex G b
  let i := G.index x
  have hi : N.mem (F.value i) b := by
    change N.mem (G.value (G.index x)) b
    simpa only [G.value_index] using hb
  obtain ⟨P,er,_,_,hv⟩ := graph_realization T E H K F core hd ht i hi
  obtain ⟨q,hq⟩ := core.graph_name_exists hd P.correct.1
  refine ⟨q,P,hq,i,er,?_⟩
  simpa only [F,i,enumerationIndex,G.value_index] using (hv i hi)

def ordinalIndex (b : U) (ho : N.OrdinalSet b) : BaseIndex (N := N) b where
  value i := i.val
  injective _ _ := Subtype.ext
  spec := ((.atom (ClassFormula.conj (ClassFormula.ordinalSpec v1)
    (ClassFormula.conj (.setEq v1 v2) (.setMem v1 v0)))) : ClassTemplate N [.set,.set,.set]).fix (s := .set) b
  correct x y := by
    simp only [holds_fix,holds_atom,ClassFormula.holds,ClassFormula.holds_ordinalSpec,
      val2,TwoSortedModel.Valuation.push]
    constructor
    · rintro ⟨hx,rfl,hb⟩
      exact ⟨⟨x,hx⟩,rfl,rfl,hb⟩
    · rintro ⟨i,rfl,rfl,hb⟩
      exact ⟨i.property,rfl,hb⟩
  covers y hy := ⟨⟨y,T.ordinal_member ho hy⟩,rfl⟩

theorem ordinal_code_exists (core : Core (Met)) {d : Aggregate T E H}
    (hd : (Met).Empty d) (i : N.Ordinal) :
    ∃ q, (Met).MarkerOrdinalCode d (mk i) q ∧ CodeValue T E H K core hd q i.val := by
  let b := T.ordinalSucc i
  let F := ordinalIndex T b.val b.property
  have ib : N.mem i.val b.val := (T.ordinalSucc_spec i _).mpr (Or.inr rfl)
  obtain ⟨P,root,carrier,arrows,val⟩ :=
    graph_realization T E H K F core hd (fun x y hxy hy => b.property.1 _ _ hxy hy) i ib
  obtain ⟨q,hq⟩ := core.graph_name_exists hd P.correct.1
  have carr (x : D) : (Met).AtomicPart x P.carrier ↔
      (Met).Empty x ∧ (x = mk i ∨ (Met).Below x (mk i)) := by
    refine (carrier x).trans ⟨?_,?_⟩
    · rintro ⟨j,rfl,hj⟩
      refine ⟨(A).empty_marker j,?_⟩
      rcases (T.ordinalSucc_spec i _).mp hj with h | h
      · exact Or.inr ((A).below_iff.mpr h)
      · exact Or.inl (congrArg mk (Subtype.ext h))
    · rintro ⟨hx,h⟩
      obtain ⟨j,rfl⟩ := (A).empty_iff.mp hx
      refine ⟨j,rfl,(T.ordinalSucc_spec i _).mpr ?_⟩
      rcases h with h | h
      · have eq : j = i := Sum.inl.inj ((A).single_injective h)
        exact Or.inr (congrArg Subtype.val eq)
      · exact Or.inl ((A).below_iff.mp h)
  refine ⟨q,⟨P.carrier,P.arrows,root ▸ hq,carr,?_⟩,P,hq,i,root,val i ib⟩
  intro x y
  refine (arrows x y).trans ⟨?_,?_⟩
  · rintro ⟨j,k,rfl,rfl,hj,hk,h⟩
    exact ⟨(carrier _).mpr ⟨j,rfl,hj⟩,(carrier _).mpr ⟨k,rfl,hk⟩,(A).below_iff.mpr h⟩
  · rintro ⟨hx,hy,h⟩
    obtain ⟨j,rfl,hj⟩ := (carrier _).mp hx
    obtain ⟨k,rfl,hk⟩ := (carrier _).mp hy
    exact ⟨j,k,rfl,rfl,hj,hk,(A).below_iff.mp h⟩

theorem ordinal_code_value (core : Core (Met)) {d : Aggregate T E H}
    (hd : (Met).Empty d) (i : N.Ordinal) {q : D}
    (hq : (Met).MarkerOrdinalCode d (mk i) q) :
    CodeValue T E H K core hd q i.val := by
  obtain ⟨q',hq',hv⟩ := ordinal_code_exists T E H K core hd i
  obtain ⟨a,e,hn,ha,he⟩ := hq
  obtain ⟨b,f,hn',hb,hf⟩ := hq'
  have ec : a = b := core.partAntisymm
    (core.part_iff_atomicParts.mpr fun z hz => (hb z).mpr ((ha z).mp hz))
    (core.part_iff_atomicParts.mpr fun z hz => (ha z).mpr ((hb z).mp hz))
  subst b
  have same (x y : D) : (Met).Edge e x y ↔ (Met).Edge f x y := (he x y).trans (hf x y).symm
  have rel (r s : D) (hr : (Met).RelationOn d a a r) (hs : (Met).RelationOn d a a s)
      (h : ∀ x y, (Met).Edge r x y → (Met).Edge s x y) :
      (Met).part r s := by
    refine core.part_iff_atomicParts.mpr ?_
    intro z hz
    rcases hr.2 z hz with e | ⟨x,y,_,_,hq⟩
    · exact e.symm ▸ hs.1
    · obtain ⟨w,hw,hw'⟩ := h x y ⟨z,hq,hz⟩
      obtain ⟨p,hp,hu⟩ := core.pair_name_exists (core.relation_carrier hr hd ⟨z,hq,hz⟩).1.1
        (core.relation_carrier hr hd ⟨z,hq,hz⟩).2.1
      have ez := hu z hq
      have ew := hu w hw
      exact (ez.trans ew.symm).symm ▸ hw' 
  have er : e = f := core.partAntisymm
    (rel e f hn.1.2.2.1 hn'.1.2.2.1 (fun x y => (same x y).mp))
    (rel f e hn'.1.2.2.1 hn.1.2.2.1 (fun x y => (same x y).mpr))
  subst f
  obtain ⟨P,hP,hv⟩ := hv
  obtain ⟨ea,ee,er⟩ := core.graph_name_injective hP hn'
  exact ⟨P,ea.symm ▸ ee.symm ▸ er.symm ▸ hn,hv⟩

end
end RepresentedProfiles
end Mereology
