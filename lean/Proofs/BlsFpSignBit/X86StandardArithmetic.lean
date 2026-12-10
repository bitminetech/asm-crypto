import Proofs.BlsFpSignBit.X86StandardCode
import Proofs.BlsFpSignBit.Arithmetic
import Proofs.BlsFpMul.X86Call
import Proofs.BlsFpSub.WordBridge
import Proofs.ModularAdd.X86Subtract

namespace Crypto.BlsFpSignBit.X86_64.StandardCall

open X86
open Crypto.BlsFpSignBit.Standard
open Crypto.BlsFpNeg (Words subLimbs modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute relative)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.P256.ModAdd.X86_64 (step_sub_operand step_sbb_operand sub_borrow sbb_borrow)

def registers (s : Cpu) : Words :=
  ⟨s.regs.get .rax, s.regs.get .rcx, s.regs.get .rdx, s.regs.get .r8, s.regs.get .r9, s.regs.get .r10⟩

def modulusPointer (s : Cpu) : Val := s.rip + BitVec.ofInt 64 (x86ModulusDelta - 26)

structure SubtractFacts (before after : Cpu) : Prop where
  memory : after.mem = before.mem
  stack : after.regs.get .rsp = before.regs.get .rsp
  output : after.regs.get .rbx = before.regs.get .rbx
  live : after.ms = none

theorem SubtractFacts.trans {s t u : Cpu} (one : SubtractFacts s t) (two : SubtractFacts t u) :
    SubtractFacts s u :=
  ⟨two.memory.trans one.memory, two.stack.trans one.stack, two.output.trans one.output, two.live⟩

theorem modulusPointer_bits (s : Cpu) : modulusPointer s = s.rip + 68790#64 := rfl

theorem read_modulus_effect (s : Cpu) (r : GPR) (next limb : Nat) (live : s.ms = none) :
    step (readModulus r next limb) s =
      {s with regs := s.regs.set r (s.mem.readSize .q
        (s.rip + 7#64 + BitVec.ofInt 64 (x86ModulusDelta + 8 * limb - next))), rip := s.rip + 7#64} := by
  unfold readModulus
  rw [step_mov_reg_mem .q r _ live rfl]
  simp [relative, Ea.addr, Ea.offset]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem difference_effect (s : Cpu) (live : s.ms = none) :
    let out := execute difference s
    registers out = (subLimbs (readLimbs s.mem (modulusPointer s)) (readLimbs s.mem (s.regs.get .rsp))).1 ∧
      SubtractFacts s out ∧ out.rip = s.rip + 71#64 := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [difference, lanes, nextLoads, subtractLimb, read_modulus_effect,
      modulusPointer_bits, x86ModulusDelta, List.zipIdx, List.zipIdxTR, execute, step_mov_reg_mem,
      step_sub_operand, step_sbb_operand, sub_borrow, sbb_borrow, Value.writeView_q, Value.trunc_q,
      registers, readLimbs, subLimbs, relative, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem,
      Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get_set_same, Regs.get_set_ne,
      Crypto.BlsFpSub.subWord_agrees, BitVec.add_assoc, live]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 7000000 in
theorem compare_effect (s : Cpu) (live : s.ms = none) :
    let out := execute compare s
    out.flags.cf = (subLimbs (registers s) (readLimbs s.mem (s.regs.get .rsp))).2 ∧
      SubtractFacts s out ∧ out.rip = s.rip + 29#64 := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp (config := {decide := true}) [compare, lanes, subtractLimb, List.zipIdx, List.zipIdxTR, execute,
      step_sub_operand, step_sbb_operand, sub_borrow, sbb_borrow, Value.writeView_q, Value.trunc_q,
      registers, readLimbs, subLimbs, Ea.addr, Ea.offset, Cpu.readOperand, Cpu.readMem,
      Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.get_set_same, Regs.get_set_ne,
      Crypto.BlsFpSub.subWord_agrees, BitVec.add_assoc, live]

def borrowWord (s : Cpu) := execute [readBorrow, widenBorrow] s

theorem widened_value (s : Cpu) (live : s.ms = none) :
    (borrowWord s).regs.get .rax = BitVec.ofNat 64 s.flags.cf.toNat := by
  let low := step readBorrow s
  have stage : low = {s with
      regs := s.regs.set .rax (Value.writeView .b (s.regs.get .rax) (if s.flags.cf then 1 else 0)),
      rip := s.rip + 3#64} := step_setcc_reg .b .rax live
  have active : low.ms = none := (congrArg Cpu.ms stage).trans live
  change (step widenBorrow low).regs.get .rax = _
  rw [widenBorrow, step_movx .zero .d .b .rax .rax active, stage]
  simp only [Regs.get_set_same, Cpu.getReg, Value.zext]
  cases flag : s.flags.cf <;> simp [Value.writeView, Value.trunc, Size.mask, Size.bits] <;> bv_kernel

end Crypto.BlsFpSignBit.X86_64.StandardCall
