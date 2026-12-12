import Mereology.OperationalCoreRestriction
import Mereology.AmbientPairs
import Mereology.OperationalFormulaTools

namespace Mereology.Paired.CoreRestriction

universe u
variable {D : Type u} {M : Structure D}

/-- Graph equality with the restricted-domain tests built in. -/
def RawGraphEq (M : Structure D) (d a b : D) : Prop :=
  ∃ (hd : Valid M d) (ha : Valid M a) (hb : Valid M b),
    (model M).EquivalentCodes ⟨d,hd⟩ ⟨a,ha⟩ ⟨b,hb⟩

theorem rawGraphEq_iff (d a b : Domain M) :
    RawGraphEq M d.val a.val b.val ↔ (model M).EquivalentCodes d a b :=
  ⟨fun ⟨_,_,_,h⟩ => h,fun h => ⟨d.property,a.property,b.property,h⟩⟩

structure GraphSource (p : OpenFormula (Domain M) n) where
  code : Mereology.Formula
  params : Nat → Domain M
  correct : ∀ (v : Fin n → Domain M) (w : Nat → Domain M),
    (∀ i : Fin n, w (2 * (n - 1 - i.val)) = v i) →
    (∀ i, i % 2 = 1 → w i = params i) → (code.realize (model M) w ↔ p.eval (model M) v)

noncomputable def GraphSource.make (p : OpenFormula (Domain M) n) (d : Domain M) :
    GraphSource p := by
  let h := OpenFormula.numbered p (model M) d
  exact ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec⟩

private def small (n i : Nat) : Prop := i % 2 = 0 ∧ i / 2 < n

private instance (n i : Nat) : Decidable (small n i) := by unfold small; infer_instance

private def route (s : Fin n → Nat) (tag i : Nat) : Nat :=
  if h : small n i then s ⟨n - 1 - i/2,by unfold small at h; omega⟩ else 64 + 4*i + tag

private theorem route_injective (s : Fin n → Nat) (hinj : Function.Injective s)
    (hs : ∀ i, s i < 64) (tag : Nat) : Function.Injective (route s tag) := by
  intro a b e
  unfold route at e
  split at e <;> split at e
  · rename_i ha hb
    have h := congrArg Fin.val (hinj e)
    change n - 1 - a / 2 = n - 1 - b / 2 at h
    unfold small at ha hb
    omega
  · rename_i ha hb
    have h := hs ⟨n-1-a/2,by unfold small at ha; omega⟩
    omega
  · rename_i ha hb
    have h := hs ⟨n-1-b/2,by unfold small at hb; omega⟩
    omega
  · omega

private def guards (slots : List Nat) : Formula :=
  match slots with
  | [] => .equal 0 0
  | s :: rest => (guard s).conj (guards rest)

private theorem guards_correct (slots : List Nat) (v : Nat → D) :
    (guards slots).realize M v ↔ ∀ s ∈ slots, Valid M (v s) := by
  induction slots with
  | nil => simp [guards, Formula.realize]
  | cons s rest ih =>
    simp only [guards,Formula.realize,guard_correct,ih,List.mem_cons]
    constructor
    · rintro ⟨hs,hr⟩ t (rfl | ht)
      · exact hs
      · exact hr t ht
    · exact fun h => ⟨h s (.inl rfl),fun t ht => h t (.inr ht)⟩

def GraphSource.place {p : OpenFormula (Domain M) n} (F : GraphSource p)
    (s : Fin n → Nat) (tag : Nat) : Formula :=
  (guards (List.ofFn s)).conj ((translate F.code).reindex (route s tag))

theorem GraphSource.place_correct {p : OpenFormula (Domain M) n} (F : GraphSource p)
    (s : Fin n → Nat) (hi : Function.Injective s) (hs : ∀ i, s i < 64)
    (tag : Nat) (v : Nat → D)
    (hParam : ∀ j, v (64 + 4*j + tag) = (F.params j).val) :
    (F.place s tag).realize M v ↔
      ∃ args : Fin n → Domain M, (∀ i, (args i).val = v (s i)) ∧ p.eval (model M) args := by
  have hGuard : (guards (List.ofFn s)).realize M v ↔ ∀ i, Valid M (v (s i)) := by
    rw [guards_correct]
    exact ⟨fun h i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩),
      fun h j hj => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj; exact h i⟩
  have equiv (args : Fin n → Domain M) (ha : ∀ i, (args i).val = v (s i)) :
      ((translate F.code).reindex (route s tag)).realize M v ↔ p.eval (model M) args := by
    rw [Formula.reindex_correct M _ (route_injective s hi hs tag)]
    let w (i : Nat) : Domain M := if h : small n i then
      args ⟨n - 1 - i/2,by unfold small at h; omega⟩ else F.params i
    have e : v ∘ route s tag = fun i => (w i).val := by
      funext i
      unfold route w
      by_cases h : small n i
      · simp [h,ha]
      · simp [h,hParam]
    rw [e,translate_correct]
    apply F.correct
    · intro i
      have hi := i.isLt
      have h : small n (2*(n-1-i.val)) := by unfold small; omega
      unfold w
      rw [dif_pos h]
      congr 1
      apply Fin.ext
      simp
      omega
    · intro j hj
      have hn : ¬ small n j := by unfold small; omega
      simp [w,hn]
  simp only [GraphSource.place,Formula.realize,hGuard]
  constructor
  · rintro ⟨h,hf⟩
    let a (i : Fin n) : Domain M := ⟨v (s i),h i⟩
    exact ⟨a,fun _ => rfl,(equiv a (fun _ => rfl)).mp hf⟩
  · rintro ⟨a,ha,hp⟩
    exact ⟨fun i => ha i ▸ (a i).property,(equiv a ha).mpr hp⟩

end Mereology.Paired.CoreRestriction
