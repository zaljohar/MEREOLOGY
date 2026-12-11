import Mereology.AmbientTreeAggregates

namespace Mereology.AmbientTreeAggregates

universe u
variable {U Cl : Type u} {N : TwoSortedModel U Cl}
variable {T : TwoSortedSetAxioms N} {P : ClassTemplate N [.set]}

open AmbientFiniteTrees (Tree branch tree_branch)

variable (labels : Aggregate T P → Aggregate T P → Prop)
local notation "K" => model T P labels

/-- The standard finite initial segments of the model's natural-number
indices. No assertion is made about indices above every standard numeral. -/
structure FiniteIndices (w : Aggregate T P) where
  token : Nat → U
  valid : ∀ i, Tree T P (token i)
  injective : Function.Injective token
  index : ∀ n, (K).Index w (singleton T P (valid n))
  next : ∀ n j, (K).Next (singleton T P (valid n)) j ↔ j = singleton T P (valid (n+1))
  below : ∀ k i, (K).Index w i → ((K).toLanguageStructure.Below i (singleton T P (valid k)) ↔
    ∃ n, n < k ∧ i = singleton T P (valid n))

noncomputable def tuple (z : U) : List U → U
  | [] => z
  | a :: as => branch T a (tuple z as)

theorem tuple_tree {z : U} (hz : Tree T P z) (xs : List U) (hxs : ∀ a ∈ xs, Tree T P a) :
    Tree T P (tuple (T := T) z xs) := by
  induction xs with
  | nil => exact hz
  | cons a as ih =>
    exact tree_branch T (hxs a (List.Mem.head _)) (ih fun b hb => hxs b (List.Mem.tail _ hb))

noncomputable def singletonList (xs : List U) (hx : ∀ a ∈ xs, Tree T P a) :
    List (Aggregate T P) :=
  match xs with
  | [] => []
  | a :: as => singleton T P (hx a (List.Mem.head _)) ::
      singletonList as (fun b hb => hx b (List.Mem.tail _ hb))

theorem fixedTuple_of_list {z : U} (hz : Tree T P z) (xs : List U)
    (hxs : ∀ a ∈ xs, Tree T P a) :
    (K).FixedTuple (singleton T P hz) (singletonList xs hxs)
      (singleton T P (tuple_tree hz xs hxs)) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have ht := tuple_tree hz as (fun x hx => hxs x (List.Mem.tail _ hx))
    refine ⟨singleton T P ht,(pair_singleton labels ..).mpr rfl,?_⟩
    exact ih (fun x hx => hxs x (List.Mem.tail _ hx))

private theorem suffix_tree {z : U} (hz : Tree T P z) {xs : List U}
    (hxs : ∀ x ∈ xs, Tree T P x) (i : Nat) :
    Tree T P (tuple (T := T) z (xs.drop i)) :=
  tuple_tree hz _ (fun x hx => hxs x (List.mem_of_mem_drop hx))

variable {w : Aggregate T P} (J : FiniteIndices labels w)

private theorem edge_recovers_right {a : U} {Z Y : Aggregate T P} (ha : Tree T P a)
    (h : (K).Edge Z (singleton T P ha) Y) :
    ∃ y, ∃ hy : Tree T P y, Y = singleton T P hy := by
  obtain ⟨p,⟨x,y,_,hY,_⟩,_⟩ := h
  obtain ⟨b,hb⟩ := Y.property.1
  have e := (hY b).mp hb
  subst b
  exact ⟨y,Y.property.2 y hb,ext T P fun q => (hY q).trans (singleton_covers T P _ q).symm⟩

/-- Build the tails relation for a finite tuple and characterize its
entries. The length can be zero. Its witness still contains the final
line pairing zero with the terminator. -/
theorem tuple_tails {z : U} (hz : Tree T P z) (hZero : J.token 0 = z)
    (xs : List U) (hxs : ∀ a ∈ xs, Tree T P a) :
    ∃ R, (K).Tails (singleton T P hz) w (singleton T P (J.valid xs.length))
      (singleton T P (tuple_tree hz xs hxs)) R ∧
      ∀ (n : Nat) (hn : n < xs.length) (a : Aggregate T P),
        (K).Entry R (singleton T P (J.valid n)) (singleton T P (J.valid (n+1))) a ↔
          ∃ h : Tree T P xs[n], a = singleton T P h := by
  let tail := fun i => tuple (T := T) z (xs.drop i)
  let ht := suffix_tree hz hxs
  let rows : List U := List.ofFn fun i : Fin (xs.length + 1) => branch T (J.token i.val) (tail i.val)
  have hRows (p : U) : p ∈ rows ↔ ∃ i, i ≤ xs.length ∧ p = branch T (J.token i) (tail i) := by
    rw [List.mem_ofFn]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,by omega,h.symm⟩,
      fun ⟨i,hi,h⟩ => ⟨⟨i,by omega⟩,h.symm⟩⟩
  obtain ⟨R,hR⟩ := finite_aggregate T P rows
    ⟨branch T (J.token 0) (tail 0),(hRows _).mpr ⟨0,Nat.zero_le _,rfl⟩⟩ (by
      intro p hp
      obtain ⟨i,_,rfl⟩ := (hRows p).mp hp
      exact tree_branch T (J.valid i) (ht i))
  have hEdge (i : Nat) (A : Aggregate T P) :
      (K).Edge R (singleton T P (J.valid i)) A ↔
        i ≤ xs.length ∧ A = singleton T P (ht i) := by
    constructor
    · intro he
      obtain ⟨x,hx,rfl⟩ := edge_recovers_right labels (J.valid i) he
      obtain ⟨j,hj,heq⟩ := (hRows _).mp ((hR _).mp ((edge_iff labels (J.valid i) hx).mp he))
      have ⟨e₁,e₂⟩ := AmbientFiniteTrees.branch_injective T heq
      have e := J.injective e₁
      subst j
      refine ⟨hj,ext T P fun a => (singleton_covers T P hx a).trans ?_⟩
      rw [e₂, singleton_covers]
    · rintro ⟨hi,rfl⟩
      exact (edge_iff labels (J.valid i) (ht i)).mpr ((hR _).mpr ((hRows _).mpr ⟨i,hi,rfl⟩))
  have hFirst : singleton T P (J.valid 0) = singleton T P hz :=
    ext T P (fun x => (singleton_covers T P (J.valid 0) x).trans
      (hZero.symm ▸ (singleton_covers T P hz x).symm))
  have hLast : singleton T P (ht xs.length) = singleton T P hz := by
    apply ext T P
    intro x
    rw [singleton_covers,singleton_covers]
    simp [tuple]
  have hTailPair (n : Nat) (hn : n < xs.length) :
      (K).pair (singleton T P (hxs xs[n] (List.getElem_mem hn))) (singleton T P (ht (n+1)))
        (singleton T P (ht n)) := by
    apply (pair_singleton labels ..).mpr
    change tail n = branch T xs[n] (tail (n+1))
    unfold tail
    rw [List.drop_eq_getElem_cons hn]
    rfl
  refine ⟨R,⟨J.index _,?_ ,?_ ,?_ ,?_⟩,?_⟩
  · exact hFirst ▸ (hEdge 0 _).mpr ⟨Nat.zero_le _,rfl⟩
  · exact hLast ▸ (hEdge xs.length _).mpr ⟨Nat.le_refl _,rfl⟩
  · intro i hi hle
    have hex : ∃ n, n ≤ xs.length ∧ i = singleton T P (J.valid n) := by
      rcases hle with rfl | hb
      · exact ⟨xs.length,Nat.le_refl _,rfl⟩
      · obtain ⟨n,hn,h⟩ := (J.below xs.length i hi).mp hb
        exact ⟨n,Nat.le_of_lt hn,h⟩
    obtain ⟨n,hn,rfl⟩ := hex
    exact ⟨_,(hEdge n _).mpr ⟨hn,rfl⟩,fun a ha => ((hEdge n a).mp ha).2⟩
  · intro i j u v hi hlt hn hu hv
    obtain ⟨n,hn',rfl⟩ := (J.below xs.length i hi).mp hlt
    obtain rfl := (J.next n j).mp hn
    obtain rfl := ((hEdge n u).mp hu).2
    obtain rfl := ((hEdge (n+1) v).mp hv).2
    exact ⟨_,hTailPair n hn'⟩
  · intro n hn a
    constructor
    · rintro ⟨u,v,hu,hv,hp⟩
      obtain rfl := ((hEdge n u).mp hu).2
      obtain rfl := ((hEdge (n+1) v).mp hv).2
      obtain ⟨x,y,hA,hB,hQ⟩ := hp
      have ey := (hB _).mp ((singleton_covers T P (ht (n+1)) _).mpr rfl)
      have eo := (hQ _).mp ((singleton_covers T P (ht n) _).mpr rfl)
      have et : tail n = branch T xs[n] (tail (n+1)) :=
        (pair_singleton labels ..).mp (hTailPair n hn)
      have e := (AmbientFiniteTrees.branch_injective T (eo.symm.trans et)).1
      let ha : Tree T P xs[n] := hxs xs[n] (List.getElem_mem hn)
      refine ⟨ha,ext T P (fun y => (hA y).trans ?_)⟩
      rw [e, singleton_covers]
    · rintro ⟨_,rfl⟩
      exact ⟨_,_,(hEdge n _).mpr ⟨by omega,rfl⟩,(hEdge (n+1) _).mpr ⟨by omega,rfl⟩,hTailPair n hn⟩

/-- A finite list of code atoms has an internal assignment witness. -/
theorem tuple_assignment {z : U} (hz : Tree T P z) (hZero : J.token 0 = z)
    (I : Aggregate T P) (xs : List U) (hxs : ∀ a ∈ xs, covers T P I a) :
    ∃ R, (K).Assignment (singleton T P hz) w I (singleton T P (J.valid xs.length))
      (singleton T P (tuple_tree hz xs (fun a ha => I.property.2 a (hxs a ha)))) R ∧
      ∀ (n : Nat) (hn : n < xs.length) (a : Aggregate T P),
        (K).Entry R (singleton T P (J.valid n)) (singleton T P (J.valid (n+1))) a ↔
          ∃ h : Tree T P xs[n], a = singleton T P h := by
  have ht (a : U) (ha : a ∈ xs) := I.property.2 a (hxs a ha)
  obtain ⟨R,hR,hr⟩ := tuple_tails labels J hz hZero xs ht
  refine ⟨R,⟨hR,?_⟩,hr⟩
  intro i j hi hn hj
  obtain ⟨n,hn',rfl⟩ := (J.below xs.length i hi).mp hn
  obtain rfl := (J.next n j).mp hj
  have ha := hxs xs[n] (List.getElem_mem hn')
  have htree := I.property.2 xs[n] ha
  exact ⟨singleton T P htree,(hr n hn' _).mpr ⟨htree,rfl⟩,
    (singleton_atomicPart labels htree).mpr ha⟩

/-- Conversely, every assignment satisfying the internal tails predicate
at a standard finite length comes from a finite list of code atoms. -/
theorem assignment_list (C : Paired.BaseTheory K)
    {z : U} (hz : Tree T P z) (hZero : J.token 0 = z)
    {I s R : Aggregate T P} {k : Nat}
    (h : (K).Assignment (singleton T P hz) w I (singleton T P (J.valid k)) s R) :
    ∃ xs : List U, xs.length = k ∧
      ∃ hxs : ∀ a ∈ xs, covers T P I a,
        s = singleton T P (tuple_tree hz xs (fun a ha => I.property.2 a (hxs a ha))) ∧
        ∀ (n : Nat) (hn : n < xs.length) a,
          (K).Entry R (singleton T P (J.valid n)) (singleton T P (J.valid (n+1))) a ↔
            ∃ hx : Tree T P xs[n], a = singleton T P hx := by
  classical
  have atRow (n : Nat) (hn : n ≤ k) :
      ∃! v, (K).Edge R (singleton T P (J.valid n)) v := by
    apply h.1.2.2.2.1 _ (J.index n)
    rcases Nat.lt_or_eq_of_le hn with hlt | rfl
    · exact Or.inr ((J.below k _ (J.index n)).mpr ⟨n,hlt,rfl⟩)
    · exact Or.inl rfl
  let tail (n : Nat) (hn : n ≤ k) := (atRow n hn).choose
  have ht (n : Nat) (hn : n ≤ k) : (K).Edge R (singleton T P (J.valid n)) (tail n hn) :=
    (atRow n hn).choose_spec.1
  have hu (n : Nat) (hn : n ≤ k) (a : Aggregate T P)
      (ha : (K).Edge R (singleton T P (J.valid n)) a) : a = tail n hn :=
    (atRow n hn).choose_spec.2 a ha
  have last : tail k (Nat.le_refl _) = singleton T P hz := (hu k (Nat.le_refl k) _ h.1.2.2.1).symm
  have first : s = tail 0 (Nat.zero_le _) := by
    apply hu 0 (Nat.zero_le k)
    have eq := AmbientTreeAggregates.ext T P
      (fun x => (singleton_covers T P (J.valid 0) x).trans
        ((show x = J.token 0 ↔ x = z from by rw [hZero]).trans (singleton_covers T P hz x).symm))
    exact eq.symm ▸ h.1.2.1
  have pick (n : Nat) (hn : n < k) :
      ∃ a, ∃ ha : covers T P I a,
        (K).pair (singleton T P (I.property.2 a ha)) (tail (n+1) (by omega)) (tail n (by omega)) := by
    obtain ⟨x,⟨u,v,hU,hV,hp⟩,hx⟩ := h.2 _ _ (J.index n)
      ((J.below k _ (J.index n)).mpr ⟨n,hn,rfl⟩) ((J.next n _).mpr rfl)
    have eu := hu n (by omega) u hU
    have ev := hu (n+1) (by omega) v hV
    obtain ⟨a,ha,rfl⟩ := atom_exists_singleton labels hx.1
    exact ⟨a,(singleton_atomicPart labels ha).mp hx,eu ▸ ev ▸ hp⟩
  let entries (n : Fin k) := (pick n.val n.isLt).choose
  have admitted (n : Fin k) : covers T P I (entries n) := (pick n.val n.isLt).choose_spec.choose
  have linked (n : Fin k) :
      (K).pair (singleton T P (I.property.2 _ (admitted n))) (tail (n.val+1) (by omega))
        (tail n.val (by omega)) := (pick n.val n.isLt).choose_spec.choose_spec
  let xs := List.ofFn entries
  have hLen : xs.length = k := List.length_ofFn
  have hxs (a : U) (ha : a ∈ xs) : covers T P I a := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact admitted i
  have treeAt (n : Nat) : Tree T P (tuple (T := T) z (xs.drop n)) :=
    suffix_tree hz (fun a ha => I.property.2 a (hxs a ha)) n
  have tailsEq (n : Nat) (hn : n ≤ k) :
      tail n hn = singleton T P (treeAt n) := by
    induction fuel : k - n generalizing n with
    | zero =>
      have en : n = k := by omega
      subst n
      apply last.trans
      apply ext T P
      intro x
      rw [singleton_covers,singleton_covers]
      have hd : xs.drop k = [] := List.drop_eq_nil_of_le (by omega)
      change x = z ↔ x = tuple (T := T) z (xs.drop k)
      rw [hd]
      rfl
    | succ fuel ih =>
      have hn' : n < k := by omega
      let j : Fin k := ⟨n,hn'⟩
      have hnext := ih (n+1) (by omega) (by omega)
      have hPair := linked j
      have hp : (K).pair (singleton T P (I.property.2 _ (admitted j)))
          (singleton T P (treeAt (n+1))) (tail n hn) := hnext ▸ hPair
      have hbranch : tuple (T := T) z (xs.drop n) =
          branch T (entries j) (tuple (T := T) z (xs.drop (n+1))) := by
        have hx : n < xs.length := by omega
        rw [List.drop_eq_getElem_cons hx]
        change branch T xs[n] _ = _
        have he : xs[n] = entries j := List.getElem_ofFn ..
        rw [he]
      have hPair' := (pair_singleton labels (I.property.2 _ (admitted j)) (treeAt (n+1))
        (treeAt n)).mpr hbranch
      exact C.pairFunctional hp hPair'
  have hAtZero := tailsEq 0 (Nat.zero_le _)
  refine ⟨xs,hLen,hxs,first.trans (by simpa using hAtZero),?_⟩
  intro n hn a
  have hn' : n < k := by omega
  let j : Fin k := ⟨n,hn'⟩
  have e : xs[n] = entries j := List.getElem_ofFn ..
  have hx : Tree T P xs[n] := I.property.2 _ (hxs _ (List.getElem_mem hn))
  have hEq : singleton T P hx = singleton T P (I.property.2 _ (admitted j)) :=
    ext T P (fun x => (singleton_covers T P hx x).trans
      ((show x = xs[n] ↔ x = entries j from by rw [e]).trans
        (singleton_covers T P (I.property.2 _ (admitted j)) x).symm))
  constructor
  · rintro ⟨u,v,hu',hv',hp⟩
    have eu := hu n (by omega) u hu'
    have ev := hu (n+1) (by omega) v hv'
    exact ⟨hx,((C.pairIdentity (eu ▸ ev ▸ hp) (linked j)).mp rfl).1.trans hEq.symm⟩
  · rintro ⟨_,rfl⟩
    exact ⟨_,_,ht n (by omega),ht (n+1) (by omega),hEq.symm ▸ linked j⟩

/-- Compare two internally represented assignments via their reconstructed
lists. The exceptional code is the actual index marker of the variable. -/
theorem agrees_except_iff_lists (xs ys : List U) {m v : Nat}
    (hx : xs.length = m) (hy : ys.length = m) {R R' : Aggregate T P}
    (hR : ∀ (n : Nat) (hn : n < xs.length) a,
      (K).Entry R (singleton T P (J.valid n)) (singleton T P (J.valid (n+1))) a ↔
        ∃ ha : Tree T P xs[n], a = singleton T P ha)
    (hR' : ∀ (n : Nat) (hn : n < ys.length) a,
      (K).Entry R' (singleton T P (J.valid n)) (singleton T P (J.valid (n+1))) a ↔
        ∃ ha : Tree T P ys[n], a = singleton T P ha)
    (hTree : ∀ x ∈ xs, Tree T P x) :
    (K).AgreesExcept w (singleton T P (J.valid m)) (singleton T P (J.valid v)) R R' ↔
      ∀ n (hn : n < m), n ≠ v → xs[n]'(by omega) = ys[n]'(by omega) := by
  have distinct (i j : Nat) : singleton T P (J.valid i) = singleton T P (J.valid j) ↔ i = j := by
    constructor
    · intro e
      apply J.injective
      exact (singleton_covers T P (J.valid j) (J.token i)).mp
        (e ▸ (singleton_covers T P (J.valid i) (J.token i)).mpr rfl)
    · rintro rfl
      rfl
  constructor
  · intro h n hn hn'
    have hxt := hTree xs[n] (List.getElem_mem (by omega : n < xs.length))
    have hh := (hR n (by omega) _).mpr ⟨hxt,rfl⟩
    have h' := (h _ _ _ (J.index n) ((J.below m _ (J.index n)).mpr ⟨n,hn,rfl⟩)
      ((J.next n _).mpr rfl) (fun e => hn' ((distinct n v).mp e))).mp hh
    obtain ⟨hyt,e⟩ := (hR' n (by omega) _).mp h'
    exact (singleton_covers T P hyt xs[n]).mp (e ▸ (singleton_covers T P hxt xs[n]).mpr rfl)
  · intro h i j a hi hlt hj hne
    obtain ⟨n,hn,rfl⟩ := (J.below m i hi).mp hlt
    obtain rfl := (J.next n j).mp hj
    have eq := h n hn (fun e => hne ((distinct n v).mpr e))
    rw [hR n (by omega),hR' n (by omega)]
    constructor
    · rintro ⟨hxt,rfl⟩
      let hyt : Tree T P ys[n] := eq ▸ hxt
      exact ⟨hyt,ext T P fun x => (singleton_covers T P hxt x).trans
        ((show x = xs[n] ↔ x = ys[n] from by rw [eq]).trans
          (singleton_covers T P hyt x).symm)⟩
    · rintro ⟨hyt,rfl⟩
      let hxt : Tree T P xs[n] := eq.symm ▸ hyt
      exact ⟨hxt,ext T P fun x => (singleton_covers T P hyt x).trans
        ((show x = ys[n] ↔ x = xs[n] from by rw [eq]).trans
          (singleton_covers T P hxt x).symm)⟩

/-- A finite parameter tuple uses its actual stage codes and decodes to
the specified bounded type at every position. -/
theorem tuple_parameters {z : U} (hz : Tree T P z) (hZero : J.token 0 = z)
    (t I B : Aggregate T P) (xs : List U) (hxs : ∀ a ∈ xs, covers T P I a)
    (hDecoded : ∀ (n : Nat) (hn : n < xs.length),
      ∃ hx : Tree T P xs[n], ∃ e, (K).Decode t I B (singleton T P hx) e ∧
        (K).IsType e ∧ (K).toLanguageStructure.Below e t) :
    (K).TypeTuple t (singleton T P hz) w I B (singleton T P (J.valid xs.length))
      (singleton T P (tuple_tree hz xs (fun a ha => I.property.2 a (hxs a ha)))) := by
  obtain ⟨R,hR,hr⟩ := tuple_assignment labels J hz hZero I xs hxs
  refine ⟨R,hR,?_⟩
  intro i hi hlt
  obtain ⟨n,hn,rfl⟩ := (J.below xs.length i hi).mp hlt
  obtain ⟨hx,e,hDec,hType,hBelow⟩ := hDecoded n hn
  exact ⟨e,⟨singleton T P (J.valid (n+1)),singleton T P hx,J.index n,
    (J.next n _).mpr rfl,(hr n hn _).mpr ⟨hx,rfl⟩,hDec⟩,hType,hBelow⟩

/-- Collect the branch pairs for the finitely many lines of a program.
The supplied line codes carry their instruction checks separately. -/
theorem formula_code_of_lines {z : U} (hz : Tree T P z) (tags : Fin 7 → Aggregate T P)
    (n m : Nat) (line : Fin (n+1) → U) (valid : ∀ i, Tree T P (line i))
    (instruction : Fin (n+1) → Paired.Instruction (Aggregate T P))
    (hline : ∀ i, (K).InstructionCode (singleton T P hz) w tags
      (singleton T P (J.valid m)) (singleton T P (J.valid i.val))
      (singleton T P (valid i)) (instruction i)) :
    ∃ F, (K).FormulaCode (singleton T P hz) w tags F (singleton T P (J.valid n))
      (singleton T P (J.valid m)) ∧
      ∀ i, (K).Edge F (singleton T P (J.valid i.val)) (singleton T P (valid i)) := by
  let xs := List.ofFn (fun i : Fin (n+1) => branch T (J.token i.val) (line i))
  have hxs (p : U) : p ∈ xs ↔ ∃ i : Fin (n+1), p = branch T (J.token i.val) (line i) := by
    rw [List.mem_ofFn]
    exact exists_congr fun _ => eq_comm
  let last : Fin (n+1) := ⟨n,by omega⟩
  obtain ⟨F,hF⟩ := finite_aggregate T P xs
    ⟨_,(hxs _).mpr ⟨last,rfl⟩⟩
    (fun p hp => by
      obtain ⟨i,rfl⟩ := (hxs p).mp hp
      exact tree_branch T (J.valid i.val) (valid i))
  have edge (i : Fin (n+1)) :
      (K).Edge F (singleton T P (J.valid i.val)) (singleton T P (valid i)) :=
    (edge_iff labels (J.valid i.val) (valid i)).mpr ((hF _).mpr ((hxs _).mpr ⟨i,rfl⟩))
  have edgeUnique (i : Fin (n+1)) (A : Aggregate T P)
      (h : (K).Edge F (singleton T P (J.valid i.val)) A) : A = singleton T P (valid i) := by
    obtain ⟨a,ha,rfl⟩ := edge_recovers_right labels (J.valid i.val) h
    obtain ⟨j,hj⟩ := (hxs _).mp ((hF _).mp ((edge_iff labels (J.valid i.val) ha).mp h))
    obtain ⟨eh₁,eh₂⟩ := AmbientFiniteTrees.branch_injective T hj
    have e : i = j := Fin.ext (J.injective eh₁)
    subst j
    exact ext T P (fun p => (singleton_covers T P ha p).trans
      ⟨fun eq => (singleton_covers T P (valid i) p).mpr (eq.trans eh₂),
       fun h => ((singleton_covers T P (valid i) p).mp h).trans eh₂.symm⟩)
  refine ⟨F,⟨J.index n,J.index m,?_⟩,edge⟩
  intro i hi
  have hIndex : ∃ j : Fin (n+1), i = singleton T P (J.valid j.val) := by
    rcases hi.2 with he | he
    · exact ⟨last,he⟩
    · obtain ⟨j,hj,he⟩ := (J.below n i hi.1).mp he
      exact ⟨⟨j,by omega⟩,he⟩
  obtain ⟨j,rfl⟩ := hIndex
  refine ⟨⟨_,edge j,edgeUnique j⟩,fun X hX => ?_⟩
  exact ⟨instruction j,(edgeUnique j X hX).symm ▸ hline j⟩

end Mereology.AmbientTreeAggregates
