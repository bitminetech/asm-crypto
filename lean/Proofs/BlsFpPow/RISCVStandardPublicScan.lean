import Proofs.BlsFpPow.RISCVStandardPublicDigit
import Proofs.BlsFpPow.RISCVStandardScan
import Proofs.BlsFpPow.RISCVStandardImages

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute runCopy Copied examine examine_effect exponentAddress)

open Crypto.RISCV64 (Addr CPU)

private theorem scan_branch {base : Addr} (c : Invocation base) {s : CPU} (i : Fin 96)
    (frame : CallerFrame c s) (position : s.pc = base + 156#64)
    (index : s.reg 19 = BitVec.ofNat 64 i.val) :
    let t := DigitSite.scan.out s
    t.pc = base + (if digit c.exponentWords.value i.val = 0 then 184#64 else 226#64) ∧
      t.reg 19 = BitVec.ofNat 64 i.val ∧
      t.reg 21 = BitVec.ofNat 64 (digit c.exponentWords.value i.val) ∧
      CallerFrame c t ∧ t.mem = s.mem := by
  obtain ⟨pc, value, kept, exp, dest, stack, mem⟩ :=
    DigitSite.scan.effect s c.exponentWords.value i index (exponent_word_at c frame i)
  refine ⟨?_, kept.trans index, value, frame.pure stack dest exp mem, mem⟩
  rw [pc, position]
  by_cases h : digit c.exponentWords.value i.val = 0 <;>
    simp [DigitSite.taken, DigitSite.displacement, h, BitVec.add_assoc]

private theorem found_nonzero {base : Addr} {c : Invocation base} {s t : CPU} {n : Nat}
    (nonzero : digit c.exponentWords.value n ≠ 0)
    (pc : t.pc = base + 226#64) (index : t.reg 19 = BitVec.ofNat 64 n)
    (value : t.reg 21 = BitVec.ofNat 64 (digit c.exponentWords.value n))
    (frame : CallerFrame c t) (mem : t.mem = s.mem) :
    ScanResult c s t (n + 1) := by
  have steps : rounds c.exponentWords.value (n + 1) = n + 1 := by simp [rounds, nonzero]
  exact ⟨frame, by simpa only [steps, Nat.add_one_ne_zero, if_false] using pc,
    fun _ => by simpa only [steps, Nat.add_sub_cancel] using index,
    fun _ => by simpa only [steps, Nat.add_sub_cancel] using value, mem⟩

private theorem found_zero {base : Addr} {c : Invocation base} {s t : CPU}
    (zero : digit c.exponentWords.value 0 = 0) (pc : t.pc = base + 190#64)
    (frame : CallerFrame c t) (mem : t.mem = s.mem) : ScanResult c s t (0 + 1) := by
  have steps : rounds c.exponentWords.value (0 + 1) = 0 := by simp [rounds, zero]
  exact ⟨frame, by simpa only [steps, if_true] using pc, fun h => (h steps).elim, fun h => (h steps).elim, mem⟩

private theorem with_leading_zero {base : Addr} {c : Invocation base} {s t out : CPU} {n : Nat}
    (zero : digit c.exponentWords.value n = 0) (positive : 0 < n)
    (scan : ScanResult c t out (n - 1 + 1)) (memory : t.mem = s.mem) : ScanResult c s out (n + 1) := by
  have count : rounds c.exponentWords.value (n + 1) = rounds c.exponentWords.value (n - 1 + 1) := by
    rw [rounds, if_pos zero, Nat.sub_add_cancel positive]
  exact ⟨scan.frame, by simpa only [count] using scan.pc, by simpa only [count] using scan.index,
    by simpa only [count] using scan.digit, scan.memory.trans memory⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem scan_leading_public {base : Addr} {a b : Invocation base} (pub : SamePublic a b)
    (s t : CPU) (n : Nat) (bound : n < 96) (left : CallerFrame a s) (right : CallerFrame b t)
    (pcS : s.pc = base + 156#64) (pcT : t.pc = base + 156#64)
    (idxS : s.reg 19 = BitVec.ofNat 64 n) (idxT : t.reg 19 = BitVec.ofNat 64 n)
    (imagesS : Images base s) (imagesT : Images base t) :
    ∃ outS outT events, events.length ≤ 10 * (n + 1) ∧ Serial base s events outS ∧ Serial base t events outT ∧
      ScanResult a s outS (n + 1) ∧ ScanResult b t outT (n + 1) := by
  induction n using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    let i : Fin 96 := ⟨n, bound⟩
    let site := DigitSite.scan
    let readyS := site.out s
    let readyT := site.out t
    have ptr : s.reg 18 = t.reg 18 := left.exponent.trans (pub.exponent.trans right.exponent.symm)
    have trace := digit_inspection_public site i idxS idxT (pcS.trans pcT.symm) ptr
    have inspectS := digit_path a site left i idxS pcS imagesS.wrapper imagesS.wrapPlacement
    have inspectT := digit_path b site right i idxT pcT imagesT.wrapper imagesT.wrapPlacement
    have shared : Serial base t (observations site.inspection s) readyT := trace.symm ▸ inspectT
    obtain ⟨posS, idxS', digitS, nextS, memS⟩ := scan_branch a i left pcS idxS
    obtain ⟨posT, idxT', digitT, nextT, memT⟩ := scan_branch b i right pcT idxT
    by_cases zero : digit a.exponentWords.value n = 0
    · have zeroT : digit b.exponentWords.value n = 0 := by rw [← pub.value]; exact zero
      have latchS : readyS.pc = base + 184#64 := by simpa only [i, Fin.val_mk, if_pos zero] using posS
      have latchT : readyT.pc = base + 184#64 := by simpa only [i, Fin.val_mk, if_pos zeroT] using posT
      have first := imagesS.wrapper_run inspectS
      have second := imagesT.wrapper_run inspectT
      have ls := LatchSite.scan.path a latchS first.wrapper first.wrapPlacement
      have lt := LatchSite.scan.path b latchT second.wrapper second.wrapPlacement
      have sameLatch := latch_public .scan (latchS.trans latchT.symm)
      have headS := inspectS.append ls
      have headT := shared.append (sameLatch.symm ▸ lt)
      have effectS := latch_effect readyS .scan i idxS'
      have effectT := latch_effect readyT .scan i idxT'
      have frameS := nextS.pure (effectS.regs 2#5 (by decide)) (effectS.regs 9#5 (by decide))
        (effectS.regs 18#5 (by decide)) effectS.memory
      have frameT := nextT.pure (effectT.regs 2#5 (by decide)) (effectT.regs 9#5 (by decide))
        (effectT.regs 18#5 (by decide)) effectT.memory
      have afterS := scan_latch_pc .scan i latchS idxS'
      have afterT := scan_latch_pc .scan i latchT idxT'
      have memoryS := effectS.memory.trans memS
      have memoryT := effectT.memory.trans memT
      have beforeCount : ((observations site.inspection s) ++ observations LatchSite.scan.code readyS).length = 10 := rfl
      by_cases endOfScan : n = 0
      · subst n
        refine ⟨_, _, _, ?_, headS, headT, ?_, ?_⟩
        · rw [beforeCount]
        · exact found_zero zero (by simpa only [i, Fin.val_mk, if_pos rfl] using afterS) frameS memoryS
        · exact found_zero zeroT (by simpa only [i, Fin.val_mk, if_pos rfl] using afterT) frameT memoryT
      · have positive : 0 < n := Nat.pos_of_ne_zero endOfScan
        obtain ⟨outS, outT, _, size, afterwardS, afterwardT, foundS, foundT⟩ := ih (n - 1) (by omega) _ _ (by omega)
          frameS frameT
          (by simpa only [i, Fin.val_mk, if_neg endOfScan, LatchSite.loopReturn] using afterS)
          (by simpa only [i, Fin.val_mk, if_neg endOfScan, LatchSite.loopReturn] using afterT)
          (LatchSite.scan.next_index i idxS' positive) (LatchSite.scan.next_index i idxT' positive)
          (imagesS.wrapper_run headS) (imagesT.wrapper_run headT)
        refine ⟨outS, outT, _, ?_, headS.append afterwardS, headT.append afterwardT,
          with_leading_zero zero positive foundS memoryS, with_leading_zero zeroT positive foundT memoryT⟩
        rw [List.length_append, beforeCount]
        omega
    · have zeroT : digit b.exponentWords.value n ≠ 0 := by rw [← pub.value]; exact zero
      refine ⟨_, _, _, ?_, inspectS, shared, ?_, ?_⟩
      · change 8 ≤ 10 * (n + 1)
        omega
      · exact found_nonzero zero (by simpa only [i, Fin.val_mk, if_neg zero] using posS) idxS' digitS nextS memS
      · exact found_nonzero zeroT (by simpa only [i, Fin.val_mk, if_neg zeroT] using posT) idxT' digitT nextT memT

end Crypto.BlsFpPow.RISCV64.Standard
