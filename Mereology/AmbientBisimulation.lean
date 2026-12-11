import Mereology.AmbientRecursion

namespace Mereology

open ClassTemplate
open TwoSortedSetAxioms (ClassRelation)

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}

local notation "v0" => Variable.zero
local notation "v1" => Variable.succ v0
local notation "v2" => Variable.succ v1
local notation "v3" => Variable.succ v2
local notation "v4" => Variable.succ v3
local notation "v5" => Variable.succ v4

namespace AmbientRecursion

variable (T : TwoSortedSetAxioms N) (R S : AmbientRecursion N)
variable (F : ClassTemplate N [.set,.set])
private abbrev Rel (x y : U) := F.holds (val2 N (s := .set) (t := .set) x y)

include T in
/-- A represented bisimulation preserves the recursively computed
membership values of graphs with the identity result constructor. -/
theorem bisim_value
    (hR : ∀ x b y, R.Result x b y → y = b)
    (hS : ∀ x b y, S.Result x b y → y = b)
    (forth : ∀ a b c, Rel F a b → R.Child c a → ∃ e, S.Child e b ∧ Rel F c e)
    (back : ∀ a b e, Rel F a b → S.Child e b → ∃ c, R.Child c a ∧ Rel F c e)
    {a b x y : U} (ab : Rel F a b) (hx : R.Value a x) (hy : S.Value b y) : x = y := by
  classical
  apply Classical.byContradiction
  intro hne
  obtain ⟨f,hf,_,fval⟩ := R.solution T
  obtain ⟨g,hg,_,gval⟩ := S.solution T
  let body : ClassTemplate N [.set,.set,.set,.class,.class,.set] :=
    (F.at2 v5 v2).conj ((mapSpec v3 v5 v1).conj ((mapSpec v4 v2 v0).conj
      (.atom (.neg (.setEq v1 v0)))))
  let p := (((((body.ex .set).ex .set).ex .set).fix (s := .class) f).fix (s := .class) g)
  have ps (a : U) : p.holds (val1 N (s := .set) a) ↔
      ∃ b x y, Rel F a b ∧ R.Value a x ∧ S.Value b y ∧ x ≠ y := by
    simp only [p,body,holds_fix,holds_ex,holds_conj,holds_at2,holds_mapSpec,holds_atom,
      ClassFormula.holds,val1,TwoSortedModel.Valuation.push,TwoSortedModel.domain,fval,gval]
    rfl
  obtain ⟨a',_,ha',hm⟩ := R.least p ⟨a,(hf a x ((fval a x).mpr hx)).1,
    (ps a).mpr ⟨b,x,y,ab,hx,hy,hne⟩⟩
  obtain ⟨b',x',y',hrel,ha,hb,hne'⟩ := (ps a').mp ha'
  have agrees (c e v w : U) (hc : R.Child c a') (hce : Rel F c e)
      (hv : R.Value c v) (hw : S.Value e w) : v = w :=
    Classical.byContradiction (fun ne => hm c hc ((ps c).mpr ⟨e,v,w,hce,hv,hw,ne⟩))
  obtain ⟨m,hm₁,hm₂⟩ := R.value_equation T ha
  obtain ⟨n,hn₁,hn₂⟩ := S.value_equation T hb
  apply hne'
  rw [hR _ _ _ hm₂,hS _ _ _ hn₂]
  apply T.extensionality
  intro z
  constructor
  · intro hz
    obtain ⟨c,hc,hv⟩ := (hm₁ z).mp hz
    obtain ⟨e,he,hce⟩ := forth a' b' c hrel hc
    obtain ⟨w,hw,_⟩ := S.value_exists T (S.edge_nodes e b' he).1
    exact (hn₁ z).mpr ⟨e,he,(agrees c e z w hc hce hv hw).symm ▸ hw⟩
  · intro hz
    obtain ⟨e,he,hv⟩ := (hn₁ z).mp hz
    obtain ⟨c,hc,hce⟩ := back a' b' e hrel he
    obtain ⟨w,hw,_⟩ := R.value_exists T (R.edge_nodes c a' hc).1
    exact (hm₁ z).mpr ⟨c,hc,(agrees c e w z hc hce hw hv) ▸ hw⟩

end AmbientRecursion
end Mereology
