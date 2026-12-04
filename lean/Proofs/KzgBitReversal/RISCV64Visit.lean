import Proofs.KzgBitReversal.RISCV64Frames
import Proofs.KzgBitReversal.RISCV64ExchangeBytes

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)

def loopCode (step finish : List Op) : Nat → List Op
  | 0 => finish
  | n + 1 => step ++ loopCode step finish n

theorem execute_loop_code (step finish : List Op) (n : Nat) (s : CPU) :
    execute (loopCode step finish n) s = repeatReverse (execute step) (execute finish) n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [loopCode, execute_append, repeatReverse, ih]

abbrev reverseCode := loopCode reverseStep reverseFinish
abbrev logCode := loopCode logStep logFinish

def visitCode {bits : Nat} (stride : Nat) (i : Index bits) : List Op :=
  setupReverse ++ reverseCode bits ++ [paired] ++
    if i.val < (reversed bits i).val then addresses ++ exchangeCode (stride / 8) else []

def visitTargets : List Reg := [6#5, 15#5, 16#5, 17#5, 28#5, 29#5, 30#5]

private theorem exchange_targets (n : Nat) : TargetSubset (exchangeCode n) visitTargets = true := by
  have one : TargetSubset exchange visitTargets = true := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [exchangeCode, TargetSubset, List.all_append] at *
    rw [one, ih]
    rfl

private theorem reverse_targets (n : Nat) : TargetSubset (reverseCode n) visitTargets = true := by
  have one : TargetSubset reverseStep visitTargets = true := by decide +kernel
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change TargetSubset (reverseStep ++ reverseCode n) visitTargets = true
    simp only [TargetSubset, List.all_append] at *
    rw [one, ih]
    rfl

theorem visit_registers {bits stride : Nat} (i : Index bits) (s : CPU) (r : Reg)
    (kept : r ∉ visitTargets) : (execute (visitCode stride i) s).reg r = s.reg r := by
  refine list_register_frame _ s r visitTargets ?_ kept
  have init : TargetSubset setupReverse visitTargets = true := by decide +kernel
  have compare : TargetSubset [paired] visitTargets = true := by decide +kernel
  have place : TargetSubset addresses visitTargets = true := by decide +kernel
  rw [visitCode]
  have reverse := reverse_targets bits
  split
  · have swap := exchange_targets (stride / 8)
    simp only [TargetSubset, List.all_append] at *
    rw [init, reverse, compare, place, swap]
    rfl
  · simp only [TargetSubset, List.all_append] at *
    rw [init, reverse, compare]
    rfl

structure VisitReady {bits : Nat} (stride : Nat) (i : Index bits) (s : CPU) : Prop where
  count : s.reg 13#5 = BitVec.ofNat 64 bits
  index : s.reg 14#5 = BitVec.ofNat 64 i.val
  strideReg : s.reg 12#5 = BitVec.ofNat 64 stride

structure VisitResult {bits : Nat} (stride : Nat) (i : Index bits) (s out : CPU) : Prop where
  values : entries (stride := stride) (s.reg 10#5) out.mem.read8 =
    visit i (entries (stride := stride) (s.reg 10#5) s.mem.read8)
  pc : out.pc = s.pc + 70#64

private theorem frame_registers (s : CPU) (r : Reg)
    (rKept : r = 10#5 ∨ r = 12#5 ∨ r = 14#5) :
    (runReverse n (execute setupReverse s)).reg r = s.reg r := by
  rcases rKept with rfl | rfl | rfl <;>
    rw [reverse_register_frame _ _ _ (by decide), setup_reverse_frame _ _ (by decide)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8500000 in
theorem visit_effect {bits stride : Nat} (s : CPU) (i : Index bits)
    (bitsFit : bits < 64) (positive : 0 < stride) (sizeFit : stride < 2 ^ 64)
    (extent : 2 ^ bits * stride ≤ 2 ^ 64) (multiple : stride % 16 = 0)
    (ready : VisitReady stride i s) :
    VisitResult stride i s (execute (visitCode stride i) s) := by
  let entered := execute setupReverse s
  let reversedState := runReverse bits entered
  let compared := paired.step reversedState
  have iFit : i.val < 2 ^ 64 := i.isLt.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit)
  have revFit : (reversed bits i).val < 2 ^ 64 :=
    (reversed bits i).isLt.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) bitsFit)
  obtain ⟨enterPC, input, count, accumulator, enterMem⟩ := setup_reverse s
  have total : entered.reg 16#5 = BitVec.ofNat 64 bits := count.trans ready.count
  have computed := run_reverse bits entered (by omega) total
  have reverseReg : reversedState.reg 17#5 = BitVec.ofNat 64 (reversed bits i).val := by
    rw [computed.value, input, accumulator, ready.index]
    change reverseWordLoop bits (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 0) = _
    rw [reverse_word_loop bits i.val 0 iFit, reverseLoop_reference]
  obtain ⟨compPC, compRegs, compMem⟩ := paired_effect reversedState
  change compared.regs = reversedState.regs at compRegs
  have liveReg (r : Reg) (rKept : r = 10#5 ∨ r = 12#5 ∨ r = 14#5) :
      compared.reg r = s.reg r := by
    have same : compared.reg r = reversedState.reg r := by
      simp only [Crypto.RISCV64.CPU.reg, compRegs]
    exact same.trans (frame_registers s r rKept)
  have compCondition : (reversedState.reg 14#5).toNat < (reversedState.reg 17#5).toNat ↔
      i.val < (reversed bits i).val := by
    rw [frame_registers s 14#5 (by simp), reverseReg, ready.index]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFit, Nat.mod_eq_of_lt revFit]
  have sameMem : compared.mem = s.mem := compMem.trans (computed.memory.trans enterMem)
  have pc : compared.pc = if i.val < (reversed bits i).val then s.pc + 30#64 else s.pc + 70#64 := by
    rw [compPC, computed.pc, enterPC]
    by_cases swaps : i.val < (reversed bits i).val <;> simp [compCondition, swaps, BitVec.add_assoc]
  by_cases swaps : i.val < (reversed bits i).val
  · let positioned := execute addresses compared
    let out := execute (exchangeCode (stride / 8)) positioned
    obtain ⟨placedPC, left, right, count, placedMem⟩ := addresses_effect compared
    have left' : positioned.reg 15#5 = s.reg 10#5 + BitVec.ofNat 64 (i.val * stride) := by
      rw [left, liveReg 10#5 (by simp), liveReg 14#5 (by simp), liveReg 12#5 (by simp),
        ready.index, ready.strideReg, BitVec.ofNat_mul]
    have right' : positioned.reg 16#5 = s.reg 10#5 + BitVec.ofNat 64 ((reversed bits i).val * stride) := by
      have compareReverse : compared.reg 17#5 = reversedState.reg 17#5 := by
        simp only [Crypto.RISCV64.CPU.reg, compRegs]
      rw [right, liveReg 10#5 (by simp), compareReverse, reverseReg, liveReg 12#5 (by simp),
        ready.strideReg, BitVec.ofNat_mul]
    have size : positioned.reg 28#5 = BitVec.ofNat 64 (8 * (stride / 8)) := by
      rw [count, liveReg 12#5 (by simp), ready.strideReg, show 8 * (stride / 8) = stride by omega]
    have effect := exchange_loop (stride / 8) positioned (by omega) size
    have memory : out.mem = exchangeMemory (stride / 8) s.mem (s.reg 10#5 + BitVec.ofNat 64 (i.val * stride))
        (s.reg 10#5 + BitVec.ofNat 64 ((reversed bits i).val * stride)) := by
      rw [effect.memory, placedMem, sameMem, left', right']
    have start : positioned.pc = s.pc + 44#64 := by
      rw [placedPC, pc, if_pos swaps, BitVec.add_assoc]
      rfl
    have final : out.pc = s.pc + 70#64 := by
      rw [effect.pc, start, if_neg (by omega : stride / 8 ≠ 0), BitVec.add_assoc]
      rfl
    have unequal : i ≠ reversed bits i := fun h => (Nat.ne_of_lt swaps) (congrArg Fin.val h)
    have code : execute (visitCode stride i) s = out := by
      rw [visitCode, if_pos swaps, execute_append, execute_append, execute_append, execute_append, execute_loop_code]
      rfl
    rw [code]
    refine ⟨?_, final⟩
    funext row byte
    have byteIn : 0 ≤ byte.val ∧ byte.val < 0 + 8 * (stride / 8) := by have := byte.isLt; omega
    have readByte := exchange_memory_byte (s.reg 10#5) s.mem extent i (reversed bits i) unequal (stride / 8)
      0 (by omega) row byte
    simp only [Nat.add_zero, if_pos byteIn] at readByte
    change out.mem.read8 (address (s.reg 10#5) row byte) = _
    rw [memory]
    simpa only [entries, visit, if_pos swaps, swap, ite_apply, Nat.add_zero, if_pos byteIn] using readByte
  · have code : execute (visitCode stride i) s = compared := by
      rw [visitCode, if_neg swaps, List.append_nil, execute_append, execute_append, execute_loop_code]
      rfl
    rw [code]
    exact ⟨by simp [sameMem, visit, swaps], by rwa [if_neg swaps] at pc⟩

end Crypto.KzgBitReversal.RISCV64
