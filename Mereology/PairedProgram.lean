import Mereology.AmbientInstructionRows

namespace Mereology.Paired

/-- All variable positions, including bound positions, fit in this width. -/
def Formula.Fits (m : Nat) : Formula → Prop
  | .equal i j | .part i j | .labels i j => i < m ∧ j < m
  | .pair i j k => i < m ∧ j < m ∧ k < m
  | .neg p => p.Fits m
  | .conj p q => p.Fits m ∧ q.Fits m
  | .ex i p => i < m ∧ p.Fits m

theorem Formula.fits_mono {m n : Nat} (h : m ≤ n) (p : Formula) : p.Fits m → p.Fits n := by
  induction p with
  | equal | part | labels => exact fun ⟨ha,hb⟩ => ⟨by omega,by omega⟩
  | pair => exact fun ⟨ha,hb,hc⟩ => ⟨by omega,by omega,by omega⟩
  | neg _ ih => exact ih
  | conj _ _ ih ih' => exact fun ⟨ha,hb⟩ => ⟨ih ha,ih' hb⟩
  | ex _ _ ih => exact fun ⟨hi,hp⟩ => ⟨by omega,ih hp⟩

theorem Formula.exists_width (p : Formula) (min : Nat) : ∃ m, min ≤ m ∧ p.Fits m := by
  induction p with
  | equal i j | part i j | labels i j => exact ⟨min+i+j+1,by omega,by exact ⟨by omega,by omega⟩⟩
  | pair i j k => exact ⟨min+i+j+k+1,by omega,by exact ⟨by omega,by omega,by omega⟩⟩
  | neg _ ih => exact ih
  | conj p q ih ih' =>
    obtain ⟨m,hm,hp⟩ := ih
    obtain ⟨n,hn,hq⟩ := ih'
    exact ⟨m+n,by omega,p.fits_mono (by omega) hp,q.fits_mono (by omega) hq⟩
  | ex i p ih =>
    obtain ⟨m,hm,hp⟩ := ih
    exact ⟨m+i+1,by omega,by omega,p.fits_mono (by omega) hp⟩

def Formula.lineCount : Formula → Nat
  | .equal .. | .part .. | .labels .. | .pair .. => 1
  | .neg p | .ex _ p => p.lineCount + 1
  | .conj p q => p.lineCount + q.lineCount + 1

theorem Formula.lineCount_pos (f : Formula) : 0 < f.lineCount := by
  cases f <;> simp [lineCount]

/-- Emit a postorder block whose line numbers start at the given offset. -/
def Formula.emit (offset : Nat) : Formula → List (Instruction Nat)
  | .equal i j => [.equal i j]
  | .part i j => [.part i j]
  | .labels i j => [.labels i j]
  | .pair i j k => [.pair i j k]
  | .neg p => p.emit offset ++ [.neg (offset + p.lineCount - 1)]
  | .conj p q => p.emit offset ++ q.emit (offset + p.lineCount) ++
      [.conj (offset + p.lineCount - 1) (offset + p.lineCount + q.lineCount - 1)]
  | .ex i p => p.emit offset ++ [.ex i (offset + p.lineCount - 1)]

@[simp] theorem Formula.length_emit (f : Formula) (offset : Nat) :
    (f.emit offset).length = f.lineCount := by
  induction f generalizing offset <;> simp_all [emit,lineCount,Nat.add_assoc]

/-- Positions remain in range and each reference points to an earlier
line of the same postorder block. -/
theorem Formula.emit_valid (f : Formula) {m : Nat} (hf : f.Fits m) (s : Nat)
    (i : Nat) (hi : i < (f.emit s).length) :
    (∀ p ∈ ((f.emit s)[i]).positions, p < m) ∧
      ∀ j ∈ ((f.emit s)[i]).references, s ≤ j ∧ j < s+i := by
  induction f generalizing s i with
  | equal a b | part a b | labels a b =>
    have ez : i = 0 := by simpa [lineCount] using hi
    subst i
    refine ⟨?_,by simp [emit,Instruction.references]⟩
    intro p hp
    simp [emit,Instruction.positions] at hp
    rcases hp with rfl | rfl
    · exact hf.1
    · exact hf.2
  | pair a b c =>
    have ez : i = 0 := by simpa [lineCount] using hi
    subst i
    refine ⟨?_,by simp [emit,Instruction.references]⟩
    intro p hp
    simp [emit,Instruction.positions] at hp
    rcases hp with rfl | rfl | rfl
    · exact hf.1
    · exact hf.2.1
    · exact hf.2.2
  | neg p ih | ex _ p ih =>
    simp only [emit]
    by_cases hl : i < p.lineCount
    · have hh : i < (p.emit s).length := by simpa
      rw [List.getElem_append_left hh]
      exact ih (by first | exact hf | exact hf.2) s i hh
    · have ei : i = p.lineCount := by simp [lineCount] at hi; omega
      subst i
      rw [List.getElem_append_right (by simp)]
      have hp := p.lineCount_pos
      constructor
      · simp [Instruction.positions] <;> exact hf.1
      · simp only [Instruction.references,length_emit,Nat.sub_self,List.getElem_cons_zero,
          List.mem_cons,List.not_mem_nil,or_false]
        rintro _ rfl
        omega
  | conj p q ihp ihq =>
    simp only [emit]
    by_cases hl : i < p.lineCount
    · have hL : i < (p.emit s).length := by simpa
      have hA : i < (p.emit s ++ q.emit (s+p.lineCount)).length := by simp; omega
      rw [List.getElem_append_left hA,List.getElem_append_left hL]
      exact ihp hf.1 s i hL
    · by_cases hm : i < p.lineCount + q.lineCount
      · have hA : i < (p.emit s ++ q.emit (s+p.lineCount)).length := by simpa
        have hL : (p.emit s).length ≤ i := by simp; omega
        rw [List.getElem_append_left hA,List.getElem_append_right hL]
        simp only [length_emit]
        obtain ⟨hpos,href⟩ := ihq hf.2 (s+p.lineCount) (i-p.lineCount) (by simp; omega)
        exact ⟨hpos,fun j hj => by have h := href j hj; omega⟩
      · have ei : i = p.lineCount + q.lineCount := by simp [lineCount] at hi; omega
        subst i
        rw [List.getElem_append_right (by simp)]
        have hp := p.lineCount_pos
        have hq := q.lineCount_pos
        constructor
        · simp [Instruction.positions]
        · simp only [Instruction.references,List.length_append,length_emit,Nat.sub_self,
            List.getElem_cons_zero,List.mem_cons,List.not_mem_nil,or_false]
          rintro _ (rfl | rfl) <;> omega

/-- Decode the final line of any embedded postorder block. The
interpretation equation only needs to hold on lines of that block. -/
theorem Formula.emit_recovers (f : Formula) (offset : Nat)
    (read : Nat → Instruction Nat) (meaning : Nat → Formula)
    (hRead : ∀ i (hi : i < (f.emit offset).length), read (offset+i) = (f.emit offset)[i])
    (hMeaning : ∀ i, offset ≤ i → i < offset+f.lineCount →
      meaning i = AmbientProfileTrees.instructionMeaning
        (fun j => if j < i then meaning j else .neg (.equal 0 0)) (read i)) :
    meaning (offset + f.lineCount - 1) = f := by
  induction f generalizing offset with
  | equal a b | part a b | labels a b | pair a b c =>
    have hr := hRead 0 (by simp [lineCount])
    simp only [lineCount,Nat.add_sub_cancel] at *
    rw [hMeaning offset (by omega) (by omega)]
    simpa [emit,AmbientProfileTrees.instructionMeaning] using
      congrArg (AmbientProfileTrees.instructionMeaning
        (fun j => if j < offset then meaning j else .neg (.equal 0 0))) hr
  | neg p ih | ex _ p ih =>
    have hp := p.lineCount_pos
    have he := ih offset (fun i hi => by
      have hi' : i < p.lineCount := by simpa using hi
      simpa only [emit,List.getElem_append_left hi] using hRead i (by simp [lineCount]; omega))
      (fun i ho hi => hMeaning i ho (by simp [lineCount]; omega))
    have hlast := hRead p.lineCount (by simp [lineCount])
    have e : offset + (p.lineCount + 1) - 1 = offset + p.lineCount := by omega
    rw [lineCount,e,hMeaning _ (by omega) (by simp [lineCount])]
    have hEnd : (p.emit offset).length ≤ p.lineCount := by simp
    simp only [emit,List.getElem_append_right hEnd,length_emit,
      Nat.sub_self,List.getElem_cons_zero] at hlast
    rw [hlast]
    simp [AmbientProfileTrees.instructionMeaning,if_pos (by omega : offset+p.lineCount-1 < offset+p.lineCount),he]
  | conj p q ihp ihq =>
    have hp := p.lineCount_pos
    have hq := q.lineCount_pos
    have hleft := ihp offset (fun i hi => by
      have hs : i < p.lineCount := by simpa using hi
      have ha : i < (p.emit offset ++ q.emit (offset+p.lineCount)).length := by simp; omega
      simpa only [emit,List.getElem_append_left ha,List.getElem_append_left hi] using
        hRead i (by simp [lineCount]; omega))
      (fun i ho hi => hMeaning i ho (by simp [lineCount]; omega))
    have hright := ihq (offset+p.lineCount) (fun i hi => by
      have hs : i < q.lineCount := by simpa using hi
      have ha : p.lineCount+i < (p.emit offset ++ q.emit (offset+p.lineCount)).length := by simp; omega
      have hL : (p.emit offset).length ≤ p.lineCount+i := by simp
      simpa only [emit,List.getElem_append_left ha,List.getElem_append_right hL,length_emit,
        Nat.add_sub_cancel_left,Nat.add_assoc] using hRead (p.lineCount+i) (by simp [lineCount]; omega))
      (fun i ho hi => hMeaning i (by omega) (by simp [lineCount]; omega))
    have hlast := hRead (p.lineCount+q.lineCount) (by simp [lineCount])
    have e : offset + (p.lineCount + q.lineCount + 1) - 1 = offset + (p.lineCount + q.lineCount) := by omega
    rw [lineCount,e,hMeaning _ (by omega) (by simp [lineCount])]
    have hEnd : (p.emit offset ++ q.emit (offset+p.lineCount)).length ≤ p.lineCount+q.lineCount := by simp
    simp only [emit,List.getElem_append_right hEnd,List.length_append,
      length_emit,Nat.sub_self,List.getElem_cons_zero] at hlast
    rw [hlast]
    simp [AmbientProfileTrees.instructionMeaning,
      if_pos (by omega : offset+p.lineCount-1 < offset+(p.lineCount+q.lineCount)),
      if_pos (by omega : offset+p.lineCount+q.lineCount-1 < offset+(p.lineCount+q.lineCount)),
      hleft,hright]

end Mereology.Paired
