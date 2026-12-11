import Mereology.AmbientTreeAggregates

namespace Mereology.AmbientTreeAggregates

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable {T : TwoSortedSetAxioms N} {P : ClassTemplate N [.set]}
open AmbientFiniteTrees (Tree branch branchGraph branchGraph_correct)
open ClassTemplate (val1 val2 val3)

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4

private def mem (x y : Variable .set Γ) : ClassTemplate N Γ := .atom (.setMem x y)
private def elem (x : Variable .set Γ) (A : Variable .class Γ) : ClassTemplate N Γ :=
  .atom (.classMem x A)

@[simp] private theorem holds_mem (x y : Variable .set Γ) (v : N.Valuation Γ) :
    (mem x y).holds v ↔ N.mem (v .set x) (v .set y) := ClassTemplate.holds_atom ..

@[simp] private theorem holds_elem (x : Variable .set Γ) (A : Variable .class Γ)
    (v : N.Valuation Γ) : (elem x A).holds v ↔ N.inClass (v .set x) (v .class A) :=
  ClassTemplate.holds_atom ..

/-- Marker codes and their ambient relational representation. -/
structure CodingMarkers (T : TwoSortedSetAxioms N) (P : ClassTemplate N [.set]) where
  marker : N.Ordinal → U
  injective : Function.Injective marker
  tree : ∀ i, Tree T P (marker i)
  graph : ClassTemplate N [.set,.set]
  graph_correct : ∀ (i : N.Ordinal) a, graph.holds (val2 N i.val a) ↔ a = marker i

variable (E : CodingMarkers T P) (G : ReverseGlobalChoice.Enumeration (N := N))

noncomputable def CodingMarkers.code (s : U) : U := E.marker (G.index s)

theorem CodingMarkers.code_injective : Function.Injective (E.code G) := by
  intro a b h
  have h' := congrArg G.value (E.injective h)
  simpa only [G.value_index] using h'

private def codeSpec : ClassTemplate N [.set,.set] :=
  let body : ClassTemplate N [.set,.class,.set,.set] :=
    (ClassTemplate.atom (.ordinalSpec v0)).conj
      ((ClassTemplate.classRelation v1 v0 v2).conj (E.graph.at2 v0 v3))
  (body.ex .set).fix (s := .class) G.relation

private theorem codeSpec_correct (s a : U) :
    (codeSpec E G).holds (val2 N s a) ↔ a = E.code G s := by
  simp only [codeSpec, ClassTemplate.holds_fix, ClassTemplate.holds_ex, ClassTemplate.holds_conj,
    ClassTemplate.holds_atom, ClassFormula.holds_ordinalSpec, ClassTemplate.holds_classRelation,
    ClassTemplate.holds_at2, val2, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  constructor
  · rintro ⟨i,hi,hg,hm⟩
    let j : N.Ordinal := ⟨i,hi⟩
    have e := (G.backward_iff j s).mp hg
    exact ((E.graph_correct j a).mp hm).trans (congrArg E.marker e)
  · rintro rfl
    exact ⟨(G.index s).val,(G.index s).property,(G.backward_iff _ s).mpr rfl,
      (E.graph_correct _ _).mpr rfl⟩

private def NonemptySubset (s S : U) : Prop :=
  (∃ x, N.mem x s) ∧ ∀ x, N.mem x s → N.mem x S

private def subsetSpec (S : U) : ClassTemplate N [.set] :=
  (((mem v0 v2).ex .set).conj (((mem v0 v2).imp (mem v0 v1)).all .set)).fix (s := .set) S

private theorem subsetSpec_correct (S s : U) :
    (subsetSpec (N := N) S).holds (val1 N s) ↔ NonemptySubset (N := N) s S := by
  simp only [subsetSpec, NonemptySubset, ClassTemplate.holds_fix, ClassTemplate.holds_conj,
    ClassTemplate.holds_ex, ClassTemplate.holds_all, ClassTemplate.holds_imp, holds_mem,
    val1, TwoSortedModel.Valuation.push, TwoSortedModel.domain]

private def codesSpec (S : U) : ClassTemplate N [.set] :=
  (((subsetSpec S).at1 v0).conj ((codeSpec E G).at2 v0 v1)).ex .set

private theorem codesSpec_correct (S a : U) :
    (codesSpec E G S).holds (val1 N a) ↔ ∃ s, NonemptySubset (N := N) s S ∧ a = E.code G s := by
  simp only [codesSpec, ClassTemplate.holds_ex, ClassTemplate.holds_conj,
    ClassTemplate.holds_at1, ClassTemplate.holds_at2, val1, TwoSortedModel.Valuation.push,
    TwoSortedModel.domain]
  exact exists_congr fun s => and_congr (subsetSpec_correct S s) (codeSpec_correct E G s a)

private noncomputable def incidenceSpec (S : U) : ClassTemplate N [.set] :=
  let body : ClassTemplate N [.set,.set,.set,.set] :=
    (((subsetSpec S).at1 v2).conj ((codeSpec E G).at2 v2 v1)).conj
      ((mem v0 v2).conj ((branchGraph T).at3 v1 v0 v3))
  ((body.ex .set).ex .set).ex .set

private theorem incidenceSpec_correct (S p : U) :
    (incidenceSpec E G S).holds (val1 N p) ↔
      ∃ s a b, NonemptySubset (N := N) s S ∧ a = E.code G s ∧ N.mem b s ∧ p = branch T a b := by
  simp only [incidenceSpec, ClassTemplate.holds_ex, ClassTemplate.holds_conj,
    ClassTemplate.holds_at1, ClassTemplate.holds_at2, ClassTemplate.holds_at3, holds_mem,
    val1, TwoSortedModel.Valuation.push, TwoSortedModel.domain]
  exact exists_congr fun s => exists_congr fun a => exists_congr fun b =>
    ⟨fun ⟨⟨hs,ha⟩,hb,hp⟩ => ⟨(subsetSpec_correct S s).mp hs,(codeSpec_correct E G s a).mp ha,
      hb,(branchGraph_correct T a b p).mp hp⟩,
     fun ⟨hs,ha,hb,hp⟩ => ⟨⟨(subsetSpec_correct S s).mpr hs,(codeSpec_correct E G s a).mpr ha⟩,
       hb,(branchGraph_correct T a b p).mpr hp⟩⟩

private theorem set_of_class {S : U} (A : Aggregate T P)
    (hA : ∀ x, covers T P A x → N.mem x S) :
    ∃ s, NonemptySubset (N := N) s S ∧ ∀ x, N.mem x s ↔ covers T P A x := by
  let F : ClassTemplate N [.set] := (elem v1 v0).fix (s := .class) A.val
  obtain ⟨s,hs⟩ := T.separation F.formula F.values S
  have h (x : U) : N.mem x s ↔ N.mem x S ∧ covers T P A x := by
    have hx : N.mem x s ↔ N.mem x S ∧ F.holds (val1 N x) := by
      simpa [ClassTemplate.holds,val1] using hs x
    exact hx.trans (and_congr Iff.rfl (by simp [F,val1,TwoSortedModel.Valuation.push,covers]))
  have hEq (x : U) := (h x).trans ⟨And.right,fun hx => ⟨hA x hx,hx⟩⟩
  exact ⟨s,⟨A.property.1.imp (fun x => (hEq x).mpr),fun x hx => ((h x).mp hx).1⟩,hEq⟩

private theorem class_of_set {S s : U} (hS : ∀ x, N.mem x S → Tree T P x)
    (hs : NonemptySubset (N := N) s S) :
    ∃ A : Aggregate T P, ∀ x, covers T P A x ↔ N.mem x s := by
  let F := AmbientFiniteTrees.setMemSpec (N := N) s
  have hF (x : U) := AmbientFiniteTrees.setMemSpec_correct (N := N) s x
  obtain ⟨A,hA⟩ := represent T P F (hs.1.imp fun x => (hF x).mpr)
    (fun x hx => hS x (hs.2 x ((hF x).mp hx)))
  exact ⟨A,fun x => (hA x).trans (hF x)⟩

include E G in
/-- Global Choice codes the ambient nonempty subsets of a stage support
set by marker atoms, and class comprehension forms the incidence table. -/
theorem stage_codes_from_support (labels : Aggregate T P → Aggregate T P → Prop)
    {t : Aggregate T P} {S : U} (hs : ∃ x, N.mem x S)
    (hS : ∀ x, N.mem x S → Tree T P x)
    (hStage : ∀ A, (model T P labels).Stage t A ↔ ∀ x, covers T P A x → N.mem x S) :
    ∃ I B, (model T P labels).StageCodes t I B := by
  let Gt := model T P labels
  have hcode (s : U) : Tree T P (E.code G s) := E.tree (G.index s)
  obtain ⟨I,hI⟩ := represent T P (codesSpec E G S)
    ⟨E.code G S,(codesSpec_correct E G S _).mpr ⟨S,⟨hs,fun _ h => h⟩,rfl⟩⟩ (by
      intro x hx
      obtain ⟨s,_,rfl⟩ := (codesSpec_correct E G S x).mp hx
      exact hcode s)
  obtain ⟨x,hx⟩ := hs
  obtain ⟨B,hB⟩ := represent T P (incidenceSpec E G S)
    ⟨branch T (E.code G S) x,(incidenceSpec_correct E G S _).mpr
      ⟨S,E.code G S,x,⟨⟨x,hx⟩,fun _ h => h⟩,rfl,hx,rfl⟩⟩ (by
      intro p hp
      obtain ⟨s,a,b,hs',rfl,hb,rfl⟩ := (incidenceSpec_correct E G S p).mp hp
      exact AmbientFiniteTrees.tree_branch T (hcode s) (hS b (hs'.2 b hb)))
  have edge (s : U) (hsub : NonemptySubset (N := N) s S) (a : U) (ha : Tree T P a) :
      Gt.Edge B (singleton T P (hcode s)) (singleton T P ha) ↔ N.mem a s := by
    refine (edge_iff labels (hcode s) ha).trans ((hB _).trans
      ((incidenceSpec_correct E G S _).trans ⟨?_,?_⟩))
    · rintro ⟨r,b,c,_,hc,hm,he⟩
      obtain ⟨he₁,he₂⟩ := AmbientFiniteTrees.branch_injective T he
      have hr : s = r := E.code_injective G (he₁.trans hc)
      exact he₂.symm ▸ hr.symm ▸ hm
    · intro hm
      exact ⟨s,E.code G s,a,hsub,rfl,hm,rfl⟩
  have decode (s : U) (hsub : NonemptySubset (N := N) s S) (A : Aggregate T P)
      (hA : ∀ a, covers T P A a ↔ N.mem a s) :
      Gt.Decode t I B (singleton T P (hcode s)) A := by
    refine ⟨(singleton_atomicPart labels (hcode s)).mpr
      ((hI _).mpr ((codesSpec_correct E G S _).mpr ⟨s,hsub,rfl⟩)),
      (hStage A).mpr (fun a ha => hsub.2 a ((hA a).mp ha)),fun a => ⟨?_,?_⟩⟩
    · intro ha
      obtain ⟨x,hx,rfl⟩ := atom_exists_singleton labels ha.1
      exact (edge s hsub x hx).mpr ((hA x).mp ((singleton_atomicPart labels hx).mp ha))
    · rintro ⟨p,hp,hpa⟩
      obtain ⟨x,y,hx,hy,hOut⟩ := hp
      obtain ⟨z,hz⟩ := a.property.1
      have hEq : a = singleton T P (a.property.2 z hz) :=
        ext T P (fun u => (hy u).trans (Iff.trans
          ⟨fun h => h.trans ((hy z).mp hz).symm,fun h => h.trans ((hy z).mp hz)⟩
          (singleton_covers T P (a.property.2 z hz) u).symm))
      have he : Gt.Edge B (singleton T P (hcode s)) (singleton T P (a.property.2 z hz)) := by
        refine ⟨p,?_ ,hpa⟩
        rw [← hEq]
        exact ⟨x,y,hx,hy,hOut⟩
      exact hEq.symm ▸ (singleton_atomicPart labels _).mpr ((hA z).mpr ((edge s hsub z _).mp he))
  refine ⟨I,B,?_,?_⟩
  · intro A ha
    obtain ⟨s,hsub,hsA⟩ := set_of_class A ((hStage A).mp ha)
    have hDec := decode s hsub A (fun x => (hsA x).symm)
    refine ⟨singleton T P (hcode s),hDec,?_⟩
    intro d hd
    obtain ⟨c,hc,rfl⟩ := atom_exists_singleton labels hd.1.1
    obtain ⟨r,hr,hcr⟩ := (codesSpec_correct E G S c).mp
      ((hI c).mp ((singleton_atomicPart labels hc).mp hd.1))
    have hcEq : singleton T P hc = singleton T P (hcode r) :=
      ext T P (fun x => (singleton_covers T P hc x).trans
        (hcr ▸ (singleton_covers T P (hcode r) x).symm))
    have he (x : U) : N.mem x r ↔ N.mem x s := by
      constructor <;> intro hm
      · have ht := hS x (hr.2 x hm)
        have h := (edge r hr x ht).mpr hm
        have hm' := (hd.2.2 _).mpr (hcEq.symm ▸ h)
        exact (hsA x).mpr ((singleton_atomicPart labels ht).mp hm')
      · have ht := hS x (hsub.2 x hm)
        have h := (hd.2.2 _).mp ((singleton_atomicPart labels ht).mpr ((hsA x).mp hm))
        exact (edge r hr x ht).mp (hcEq ▸ h)
    have ers := T.extensionality r s he
    exact ext T P (fun x => (singleton_covers T P hc x).trans
      ((show x = c ↔ x = E.code G s from by rw [hcr,ers]).trans
        (singleton_covers T P (hcode s) x).symm))
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := atom_exists_singleton labels hc.1
    obtain ⟨s,hsub,rfl⟩ := (codesSpec_correct E G S a).mp
      ((hI a).mp ((singleton_atomicPart labels ha).mp hc))
    obtain ⟨A,hA⟩ := class_of_set hS hsub
    refine ⟨A,decode s hsub A hA,?_⟩
    intro Y hY
    apply ext T P
    intro x
    constructor
    · intro hx
      have ht := Y.property.2 x hx
      exact (hA x).mpr ((edge s hsub x ht).mp
        ((hY.2.2 _).mp ((singleton_atomicPart labels ht).mpr hx)))
    · intro hx
      have ht := A.property.2 x hx
      exact (singleton_atomicPart labels ht).mp
        ((hY.2.2 _).mpr ((edge s hsub x ht).mpr ((hA x).mp hx)))

end Mereology.AmbientTreeAggregates
