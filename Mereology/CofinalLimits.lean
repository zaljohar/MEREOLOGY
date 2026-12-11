import Mereology.Orbits

namespace Mereology
open LanguageStructure

universe u
variable {D : Type u} {M : LanguageStructure D}

namespace LanguageStructure
variable (M : LanguageStructure D)

def Cut (i n : D) : Prop := i = n ∨ M.Below i n

def Tail (l i x : D) : Prop :=
  ∃ e, M.HasType x e ∧ M.Cut i e ∧ M.Below e l

def Seed (l i x : D) : Prop :=
  M.HasType x l ∧ M.Extension (M.Tail l i) x

def Selected (l r i y : D) : Prop :=
  M.HasLabelIn y r ∧ ∃ x, M.Seed l i x ∧ M.Orbit x y

def LeastAbove (x a y : D) : Prop :=
  M.Orbit x y ∧ ∃ b, M.HasType y b ∧ M.Below a b ∧
    ∀ c, M.HasOrbitMarker x c → M.Below a c → c ≠ b → M.Below b c

def Advance (l i y w : D) : Prop :=
  ∃ x a, M.Seed l i x ∧ M.HasType y a ∧ M.LeastAbove x a w

def Run (l z n r : D) : Prop :=
  (∀ i, M.Cut i n → ∃! y, M.Selected l r i y) ∧
  (∀ y, M.Selected l r z y → M.Seed l z y) ∧
  ∀ i j y w, M.Next i j → M.Cut j n → M.Selected l r i y →
    M.Selected l r j w → M.Advance l j y w

def Endpoint (l z n y : D) : Prop :=
  ∃ r, M.Run l z n r ∧ M.Selected l r n y

def Output (l z k x b : D) : Prop :=
  ∃ n y, M.Below n k ∧ M.Seed l n x ∧ M.Endpoint l z n y ∧ M.HasType y b

def OutputMarker (l z k b : D) : Prop := ∃ x, M.Output l z k x b

end LanguageStructure

namespace Core
variable (T : Core M)
include T

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

private theorem cut_trans {a b c : D} (h : M.Cut a b) (g : M.Cut b c) : M.Cut a c := by
  rcases h with rfl | h
  · exact g
  rcases g with rfl | g
  · exact Or.inr h
  · exact Or.inr (T.below_trans h g)

private theorem cut_next {i a b : D} (hi : M.Cut i b) (hn : M.Next a b) :
    M.Cut i a ∨ i = b := by
  rcases hi with h | h
  · exact Or.inr h
  rcases T.below_trichotomy h.1.1 hn.1.1.1 with hia | e | hai
  · exact Or.inl (Or.inr hia)
  · exact Or.inl (Or.inl e)
  · exact (T.next_no_between hn hai h).elim

private theorem cut_next_ne {i a b : D} (hi : M.Cut i a) (hn : M.Next a b) : i ≠ b := by
  rcases hi with e | hia
  · exact e.symm ▸ hn.1.2
  · exact (T.below_trans hia hn.1).2

private theorem prev_unique {a i b : D} (ha : M.Next a b) (hi : M.Next i b) : i = a := by
  rcases T.below_trichotomy hi.1.1.1 ha.1.1.1 with h | h | h
  · exact (T.next_no_between hi h ha.1).elim
  · exact h
  · exact (T.next_no_between ha h hi.1).elim

private theorem seed_exists {l i : D} (hl : M.Limit l) (hi : M.Below i l) :
    ∃! x, M.Seed l i x := by
  have hd : Definable₁ M (M.Tail l i) := by first_order
  obtain ⟨u, hu⟩ := T.restriction i hi.1.1
  obtain ⟨x, hx, hxp⟩ := T.limitComprehension _ l hd hl.1
    (Exists.intro u ⟨i, hu, Or.inl rfl, hi⟩)
    (fun _ ⟨e, he, _, heb⟩ => ⟨e, he, heb⟩) (by
      intro a ha
      rcases T.below_trichotomy hi.1.1 ha.1.1 with h | h | h
      · obtain ⟨b, hab, hbl⟩ := hl.2.2 a ha
        obtain ⟨w, hw⟩ := T.restriction b hbl.1.1
        exact ⟨w, b, ⟨b, hw, Or.inr (T.below_trans h hab), hbl⟩, hw, hab⟩
      · obtain ⟨b, hab, hbl⟩ := hl.2.2 a ha
        obtain ⟨w, hw⟩ := T.restriction b hbl.1.1
        exact ⟨w, b, ⟨b, hw, Or.inr (h.symm ▸ hab), hbl⟩, hw, hab⟩
      · exact ⟨u, i, ⟨i, hu, Or.inl rfl, hi⟩, hu, h⟩)
  exact ⟨x, ⟨hx, hxp⟩, fun y hy =>
    T.labeled_extensionality hy.1 hx (fun w => (hy.2 w).trans (hxp w).symm)⟩

private theorem seed_index {l i j x : D} (hi : M.Seed l i x) (hj : M.Seed l j x)
    (hil : M.Below i l) (hjl : M.Below j l) : i = j := by
  have hcut (i j : D) (hi : M.Seed l i x) (hj : M.Seed l j x) (hil : M.Below i l) :
      M.Cut j i := by
    obtain ⟨y, hy⟩ := T.restriction i hil.1.1
    obtain ⟨b, hb, hjb, _⟩ := (hj.2 y).mp ((hi.2 y).mpr ⟨i, hy, Or.inl rfl, hil⟩)
    exact (T.same_empty hb hy) ▸ hjb
  rcases hcut i j hi hj hil with e | h
  · exact e.symm
  rcases hcut j i hj hi hjl with e | h'
  · exact e
  · exact (T.below_asymm h h').elim

private theorem selected_orbit_index {l i j y x x' : D}
    (hi : M.Below i l) (hj : M.Below j l) (hx : M.Seed l i x) (hx' : M.Seed l j x')
    (hy : M.Orbit x y) (hy' : M.Orbit x' y) : i = j := by
  by_cases e : x = x'
  · exact T.seed_index hx (e.symm ▸ hx') hi hj
  · exact (T.orbits_disjoint hx.1 hx'.1 e y hy hy').elim

private theorem least_above {x l a : D} (hx : M.HasType x l) (hl : M.LastLimit l)
    (ha : M.Empty a) : ∃! y, M.LeastAbove x a y := by
  have hd : Definable₁ M (fun b => M.HasOrbitMarker x b ∧ M.Below a b) := by first_order
  obtain ⟨b, hb, huniq⟩ := T.least_of_definable _ hd
    (T.orbit_cofinal_of_last hx hl a ha) (fun _ h => h.2.1.2.1)
  obtain ⟨y, hy, hyb⟩ := hb.1.1
  refine ⟨y, ⟨hy, b, hyb, hb.1.2, fun c hc hac => hb.2 c ⟨hc, hac⟩⟩, ?_⟩
  intro w hw
  obtain ⟨c, hc, hac, hmin⟩ := hw.2
  have e := huniq c ⟨⟨⟨w, hw.1, hc⟩, hac⟩, fun d hd => hmin d hd.1 hd.2⟩
  exact T.orbit_same_marker hw.1 hy (e ▸ hc) hyb

private theorem advance {l i y : D} (hl : M.LastLimit l) (hi : M.Below i l)
    (hy : M.Labeled y) : ∃! w, M.Advance l i y w := by
  obtain ⟨x, hx, hxu⟩ := T.seed_exists hl.1 hi
  obtain ⟨a, ha, hau⟩ := T.type_exists hy
  obtain ⟨w, hw, hwu⟩ := T.least_above hx.1 hl ha.2.1
  refine ⟨w, ⟨x, a, hx, ha, hw⟩, ?_⟩
  intro w' ⟨x', a', hx', ha', hw'⟩
  exact hwu w' (hxu x' hx' ▸ (hau a' ha' ▸ hw'))

private theorem endpoint_all {l k z : D} (hl : M.LastLimit l) (hk : M.LeastLimit k)
    (hz : M.First z) : ∀ n, M.Below n k → ∃! y, M.Endpoint l z n y := by
  have hkl : M.Cut k l := by
    by_cases e : l = k
    · exact Or.inl e.symm
    · exact Or.inr (hk.2 l hl.1 e)
  have toL (n : D) (hn : M.Below n k) : M.Below n l := by
    rcases hkl with e | h
    · exact e ▸ hn
    · exact T.below_trans hn h
  have hzk := T.first_below_limit hz hk.1
  have hd : Definable₁ M (fun n => M.Below n k ∧ ¬ ∃! y, M.Endpoint l z n y) := by
    first_order
  apply T.initial_induction hz hk (fun n => ∃! y, M.Endpoint l z n y) hd
  · obtain ⟨x, hx, hxu⟩ := T.seed_exists hl.1 (toL z hzk)
    obtain ⟨a, ha⟩ := hx.1.1
    have hsel : M.Selected l a z x :=
      ⟨⟨a, ha, T.partRefl a⟩, x, hx, orbit_refl hx.1.1⟩
    have only (y : D) (h : M.Selected l a z y) : y = x := by
      obtain ⟨⟨b, hb, hba⟩, _⟩ := h
      exact (T.labelBijective hb ha).mp ((T.labelAtomic ha) b hba)
    refine ⟨x, ⟨a, ⟨?_, ?_, ?_⟩, hsel⟩, ?_⟩
    · intro i hi
      rcases hi with rfl | hi
      · exact ⟨x, hsel, only⟩
      · exact (T.first_no_below hz hi).elim
    · intro y hy
      exact (only y hy).symm ▸ hx
    · intro i j y w hij hj _ _
      rcases hj with rfl | hj
      · exact (T.first_no_below hz hij.1).elim
      · exact (T.first_no_below hz hj).elim
    · intro y ⟨r, hr, hy⟩
      exact hxu y (hr.2.1 y hy)
  · intro a b hab hb ⟨y, ⟨old, hOld, hY⟩, hYu⟩
    have hak : M.Below a k := T.below_trans hab.1 hb
    have hbL := toL b hb
    have labelY : M.Labeled y := ⟨hY.1.choose, hY.1.choose_spec.1⟩
    obtain ⟨w, hW, hWu⟩ := T.advance hl hbL labelY
    obtain ⟨seed, m, hSeed, hYm, hWorbit⟩ := hW
    obtain ⟨d, hdw⟩ := hWorbit.1.2.1
    let predicate (q : D) : Prop := ∃ v, M.labels q v ∧
      (v = w ∨ ∃ i, M.Cut i a ∧ M.Selected l old i v)
    have hp : Definable₁ M predicate := by first_order
    obtain ⟨r, hr⟩ := T.atomicComprehension _ hp (Exists.intro d ⟨T.labelAtomic hdw, w, hdw, Or.inl rfl⟩)
    have hparts (v : D) (hv : M.Labeled v) : M.HasLabelIn v r ↔
        v = w ∨ ∃ i, M.Cut i a ∧ M.Selected l old i v := by
      constructor
      · rintro ⟨q, hq, hqp⟩
        obtain ⟨v', hv', h⟩ := ((hr q).mp ⟨T.labelAtomic hq, hqp⟩).2
        exact ((T.labelBijective hv' hq).mp rfl) ▸ h
      · intro h
        obtain ⟨q, hq⟩ := hv
        exact ⟨q, hq, ((hr q).mpr ⟨T.labelAtomic hq, v, hq, h⟩).2⟩
    have prefixToL (i : D) (hi : M.Cut i a) : M.Below i l := by
      rcases hi with e | h
      · exact e.symm ▸ toL a hak
      · exact T.below_trans h (toL a hak)
    have oldIff (i v : D) (hi : M.Cut i a) :
        M.Selected l r i v ↔ M.Selected l old i v := by
      constructor
      · rintro ⟨hpv, x, hx, ho⟩
        rcases (hparts v ho.2.1).mp hpv with e | ⟨j, hj, hsel⟩
        · have eq := T.selected_orbit_index (prefixToL i hi) hbL hx hSeed (e ▸ ho) hWorbit.1
          exact (T.cut_next_ne hi hab eq).elim
        · exact ⟨hsel.1, x, hx, ho⟩
      · rintro h
        obtain ⟨hv, x, hx, ho⟩ := h
        exact ⟨(hparts v ho.2.1).mpr (Or.inr ⟨i, hi, ⟨hv, x, hx, ho⟩⟩), x, hx, ho⟩
    have newIff (v : D) : M.Selected l r b v ↔ v = w := by
      constructor
      · rintro ⟨hpv, x, hx, ho⟩
        rcases (hparts v ho.2.1).mp hpv with e | ⟨j, hj, _, x', hx', ho'⟩
        · exact e
        · have e := T.selected_orbit_index (prefixToL j hj) hbL hx' hx ho' ho
          exact (T.cut_next_ne hj hab e).elim
      · intro e
        subst v
        exact ⟨(hparts w hWorbit.1.2.1).mpr (Or.inl rfl), seed, hSeed, hWorbit.1⟩
    have hzA : M.Cut z a := by
      by_cases e : a = z
      · exact Or.inl e.symm
      · exact Or.inr (hz.2 a hab.1.1.1 e)
    have hRun : M.Run l z b r := by
      refine ⟨?_, fun v hv => hOld.2.1 v ((oldIff z v hzA).mp hv), ?_⟩
      · intro i hi
        rcases T.cut_next hi hab with hp | rfl
        · obtain ⟨v, hv, hvu⟩ := hOld.1 i hp
          exact ⟨v, (oldIff i v hp).mpr hv, fun v' hv' => hvu v' ((oldIff i v' hp).mp hv')⟩
        · exact ⟨w, (newIff w).mpr rfl, fun v hv => (newIff v).mp hv⟩
      · intro i j v u hij hj hv hu
        rcases T.cut_next hj hab with hjA | rfl
        · have hiA := T.cut_trans (Or.inr hij.1) hjA
          exact hOld.2.2 i j v u hij hjA ((oldIff i v hiA).mp hv) ((oldIff j u hjA).mp hu)
        · have eq := T.prev_unique hab hij
          subst i
          have hV := hYu v ⟨old, hOld, (oldIff a v (Or.inl rfl)).mp hv⟩
          have hU := (newIff u).mp hu
          exact hV.symm ▸ (hU.symm ▸ ⟨seed, m, hSeed, hYm, hWorbit⟩)
    refine ⟨w, ⟨r, hRun, (newIff w).mpr rfl⟩, ?_⟩
    intro v ⟨r', hr', hv⟩
    have hRestrict : M.Run l z a r' :=
      ⟨fun i hi => hr'.1 i (T.cut_trans hi (Or.inr hab.1)), hr'.2.1,
        fun i j u v hij hj => hr'.2.2 i j u v hij (T.cut_trans hj (Or.inr hab.1))⟩
    obtain ⟨prev, hp, _⟩ := hRestrict.1 a (Or.inl rfl)
    have e := hYu prev ⟨r', hRestrict, hp⟩
    exact hWu v (e ▸ hr'.2.2 a b prev v hab (Or.inl rfl) hp hv)

theorem cofinal_limits :
    ∀ a, M.Empty a → ∃ l, M.Limit l ∧ M.Below a l := by
  rcases T.limits_cofinal_or_last with h | ⟨l, hl⟩
  · exact h
  exfalso
  obtain ⟨k, hk⟩ := T.least_limit_exists
  obtain ⟨z, hz⟩ := T.first_exists
  have hzk := T.first_below_limit hz hk.1
  have toL (n : D) (hn : M.Below n k) : M.Below n l := by
    by_cases e : l = k
    · exact e.symm ▸ hn
    · exact T.below_trans hn (hk.2 l hl.1 e)
  have hd : Definable₁ M (fun x => ∃ n, M.Below n k ∧ M.Seed l n x) := by first_order
  obtain ⟨s, hs, hex⟩ := T.successorComprehension _ hd
    (Exists.intro l ⟨hl.1.1, fun _ ⟨_, _, hx⟩ => hx.1⟩)
  have hf : Definable₂ M (M.Output l z k) := by first_order
  have htotal : ∀ x, M.Member x s → ∃! b, M.Empty b ∧ M.Output l z k x b := by
    intro x hx
    obtain ⟨n, hn, hnx⟩ := (hex x).mp hx
    obtain ⟨y, hy, hyu⟩ := T.endpoint_all hl hk hz n hn
    obtain ⟨r, hr, hsel⟩ := hy
    obtain ⟨b, hb, hbu⟩ := T.type_exists ⟨hsel.1.choose, hsel.1.choose_spec.1⟩
    refine ⟨b, ⟨hb.2.1, n, y, hn, hnx, ⟨r, hr, hsel⟩, hb⟩, ?_⟩
    intro b' ⟨_, n', y', hn', hnx', hy', hb'⟩
    have hnEq := T.seed_index hnx' hnx (toL n' hn') (toL n hn)
    exact hbu b' ((hyu y' (hnEq ▸ hy')) ▸ hb')
  obtain ⟨upper, hupper, hUpper⟩ := T.cofinalBoundedness _ hf s hs htotal
  have hone : M.OutputMarker l z k l := by
    obtain ⟨x, hx, _⟩ := T.seed_exists hl.1 (toL z hzk)
    obtain ⟨y, ⟨r, hr, hsel⟩, _⟩ := T.endpoint_all hl hk hz z hzk
    exact ⟨x, z, y, hzk, hx, ⟨r, hr, hsel⟩, (hr.2.1 y hsel).1⟩
  have hmore (a : D) (ha : M.OutputMarker l z k a) :
      ∃ b, M.OutputMarker l z k b ∧ M.Below a b := by
    obtain ⟨x, n, y, hn, hx, hy, hya⟩ := ha
    obtain ⟨m, hm⟩ := T.next_exists hn.1.1
    have hmk := T.next_below_limit hk.1 hn hm
    obtain ⟨x', hx', _⟩ := T.seed_exists hl.1 (toL m hmk)
    obtain ⟨v, ⟨r, hr, hvr⟩, _⟩ := T.endpoint_all hl hk hz m hmk
    have hc : M.Cut n m := Or.inr hm.1
    have hRestrict : M.Run l z n r :=
      ⟨fun i hi => hr.1 i (T.cut_trans hi hc), hr.2.1,
        fun i j u v hij hj => hr.2.2 i j u v hij (T.cut_trans hj hc)⟩
    obtain ⟨y', hy'r, _⟩ := hRestrict.1 n (Or.inl rfl)
    obtain ⟨canonical, _, huniq⟩ := T.endpoint_all hl hk hz n hn
    have eu := (huniq y' ⟨r, hRestrict, hy'r⟩).trans (huniq y hy).symm
    obtain ⟨_, a', _, hy'a', _, b, hvb, hab, _⟩ :=
      hr.2.2 n m y' v hm (Or.inl rfl) hy'r hvr
    exact ⟨b, ⟨x', m, v, hmk, hx', ⟨r, hr, hvr⟩, hvb⟩,
      (T.same_empty (eu ▸ hy'a') hya) ▸ hab⟩
  have hu : ∀ b, M.OutputMarker l z k b → M.Below b upper := by
    intro b ⟨x, n, y, hn, hx, hy, hb⟩
    exact hUpper x b ((hex x).mpr ⟨n, hn, hx⟩) hb.2.1 ⟨n, y, hn, hx, hy, hb⟩
  have hdu : Definable₁ M (fun b => M.Empty b ∧
      ∀ a, M.OutputMarker l z k a → M.Below a b) := by first_order
  obtain ⟨p, hp, hp', _⟩ := T.supremum_limit _ hdu (Exists.intro l hone) hmore
    (Exists.intro upper ⟨hupper, hu⟩)
  have hlp := hp' l hone
  exact T.below_asymm hlp (hl.2 p hp (Ne.symm hlp.2))

end Core
end Mereology
