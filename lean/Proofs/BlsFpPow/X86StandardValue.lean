import Proofs.BlsFpPow.X86StandardRound
import Proofs.BlsFpPow.X86StandardTableScan

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 16000 in
theorem run_rounds {base : Val} (c : Invocation false base) (s : Cpu) (power n : Nat)
    (fit : n ≤ 96) (current : Accumulator c s power)
    (position : s.rip = base + (if n = 0 then 651#64 else 430#64))
    (index : 0 < n → s.regs.get .r12 = BitVec.ofNat 64 (n - 1))
    (code : loaded (instructions false) base s) (child : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s) :
    ∃ out events, Native false base c.authority s events out ∧ out.rip = base + 651#64 ∧
      Accumulator c out ((digitsFromHigh c.exponentWords.value n).foldl appendDigit power) := by
  induction n generalizing s power with
  | zero => exact ⟨s, [], .done false base c.authority s, position, current⟩
  | succ n ih =>
    let i : Fin 96 := ⟨n, by omega⟩
    have pc : s.rip = base + 430#64 := by simpa using position
    have atCounter : s.regs.get .r12 = BitVec.ofNat 64 i.val := index (by omega)
    obtain ⟨out, _, step, after, next, count⟩ := round_step c i power current pc atCounter code child
    obtain ⟨finished, _, tail, returnPC, result⟩ := ih out (appendDigit power (digit c.exponentWords.value n))
      (by omega) after next count (step.keeps_code c.wrapperRights code) (step.keeps_code c.productRights child)
    exact ⟨finished, _, step.append tail, returnPC, result⟩

structure Evaluated {base : Val} (c : Invocation false base) (s : Cpu) : Prop where
  frame : TableFrame c s
  value : (slotWords c.cpu s 0).value = tableValue c c.exponentWords.value
  pc : s.rip = base + 651#64

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7000000 in
private theorem execute_scanned {base : Val} (c : Invocation false base) {initial s : Cpu}
    (scan : ScanResult c initial s 96) (code : loaded (instructions false) base s)
    (child : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) s)
    (entries : ∀ i : Fin 16, (slotWords c.cpu s (digitSlot i)).value = tableValue c i.val) :
    ∃ out events, Native false base c.authority s events out ∧ Evaluated c out := by
  let e := c.exponentWords.value
  let count := rounds e 96
  have fit := exponent_value_fits c.exponentWords
  have total := scanned_digits e fit
  by_cases zero : count = 0
  · have pc : s.rip = base + BitVec.ofNat 64 257 := by
      change rounds c.exponentWords.value 96 = 0 at zero
      simpa only [zero, if_true] using scan.pc
    obtain ⟨out, _, path, atReturn, ready, value⟩ := zero_accumulator c s scan.frame pc code
    have exponentZero : e = 0 := by
      change (digitsFromHigh e count).foldl appendDigit 0 = e at total
      rw [zero] at total
      exact total.symm
    refine ⟨out, _, Native.ofWrapper path, ⟨ready, ?_, atReturn⟩⟩
    change (slotWords c.cpu out 0).value = tableValue c e
    rw [exponentZero, table_zero]
    exact value
  · let high : Fin 96 := ⟨count - 1, by have := rounds_le e 96; omega⟩
    let first : Fin 16 := ⟨digit e high.val, digit_bound ..⟩
    have pc : s.rip = base + BitVec.ofNat 64 319 := by
      change rounds c.exponentWords.value 96 ≠ 0 at zero
      simpa only [if_neg zero] using scan.pc
    have selection : s.regs.get .rax = BitVec.ofNat 64 first.val := scan.digit zero
    obtain ⟨t, _, copy, nextPC, accu, oldCounter⟩ :=
      leading_accumulator c s first scan.frame pc selection code entries
    have highIndex : t.regs.get .r12 = BitVec.ofNat 64 high.val := oldCounter.trans (scan.index zero)
    obtain ⟨latch, advanced, startPC, countDown⟩ :=
      run_latch_exact c high first.val .first accu nextPC highIndex (copy.keeps_code c.wrapperRights code)
    have head := Native.ofWrapper (copy.append latch)
    obtain ⟨out, _, run, finalPC, result⟩ := run_rounds c _ first.val high.val (by have := high.isLt; omega) advanced
      startPC countDown (head.keeps_code c.wrapperRights code) (head.keeps_code c.productRights child)
    refine ⟨out, _, head.append run, ⟨result.frame, ?_, finalPC⟩⟩
    have sized : count = high.val + 1 := by change count = count - 1 + 1; omega
    have exact : (digitsFromHigh e high.val).foldl appendDigit first.val = e := by
      change (digitsFromHigh e count).foldl appendDigit 0 = e at total
      rw [sized, digitsFromHigh, List.foldl_cons, appendDigit, Nat.zero_mul, Nat.zero_add] at total
      exact total
    have value := result.value
    change (slotWords c.cpu out 0).value = tableValue c e
    rw [← exact]
    exact value

theorem evaluate {base : Val} (c : Invocation false base) :
    ∃ out events, Native false base c.authority c.cpu events out ∧ Evaluated c out := by
  obtain ⟨s, _, before, scan, entries⟩ := table_and_scan c
  obtain ⟨out, _, after, result⟩ := execute_scanned c scan
    (before.keeps_code c.wrapperRights c.image) (before.keeps_code c.productRights c.multiply) entries
  exact ⟨out, _, before.append after, result⟩

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
