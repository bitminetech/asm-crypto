import Proofs.KzgBitReversal.X86Effects
import Proofs.KzgBitReversal.ReverseWords
import Proofs.ChaCha20.KernelBV

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def reverseData : List Instr := (reverseStep.drop 2).take 5
def reverseBack : Instr := ⟨.jmp (.rel (-23#64)), 2⟩

theorem data_partition : reverseStep = reverseGuard ++ reverseData ++ [reverseBack] := rfl

private theorem trunc_low (value : Val) : Value.trunc .d value &&& 1#64 = value &&& 1#64 := by
  unfold Value.trunc Size.mask
  bv_kernel

private theorem trunc_bit (value : Val) : Value.trunc .d (value &&& 1#64) = value &&& 1#64 := by
  unfold Value.trunc Size.mask
  bv_kernel

private def maskLow : List Instr := reverseData.take 2
private def appendLow : Instr := ⟨.lea .q .r15 {base := some .rdx, index := some .r15, scale := .s2}, 4⟩
private def shiftCount : List Instr := reverseData.drop 3

private theorem phase_partition : reverseData = maskLow ++ [appendLow] ++ shiftCount := rfl

open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 8192 in
private theorem mask_low (s : Cpu) (live : s.ms = none) :
    let out := execute maskLow s
    out.regs = s.regs.set .rdx (s.regs.get .rax &&& 1#64) ∧
      out.rip = s.rip + 5#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [maskLow, reverseData, reverseStep, List.drop, List.take, execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_reg .d .rdx .rax live]
  simp (config := {decide := true}) [step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, Value.trunc_q,
    wellFormed2, Operand.isMem, show Value.trunc .d 1#64 = 1#64 from rfl, trunc_low, trunc_bit, BitVec.add_assoc]

private theorem append_low (s : Cpu) (live : s.ms = none) :
    let out := step appendLow s
    out.regs = s.regs.set .r15 (s.regs.get .rdx + s.regs.get .r15 * 2) ∧
      out.rip = s.rip + 4#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  unfold appendLow
  rw [step_lea _ _ _ live rfl]
  simp [Ea.offset, Scale.toVal, Cpu.getReg, Value.writeView_q, BitVec.add_assoc, live]

set_option maxRecDepth 8192 in
private theorem shift_count (s : Cpu) (live : s.ms = none) :
    let out := execute shiftCount s
    out.regs = (s.regs.set .rax (s.regs.get .rax >>> (1 : Nat))).set .rcx (s.regs.get .rcx - 1#64) ∧
      out.rip = s.rip + 7#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp only [shiftCount, reverseData, reverseStep, immediate, List.drop, List.take, execute,
    List.foldl_cons, List.foldl_nil]
  have shifted : (step ⟨.shift .shr .q (.reg .rax) (.imm8 1), 3⟩ s).ms = none := by
    simp (config := {decide := true}) [step, Cpu.stopped, Op.lockIllegal, Cpu.readOperand,
      Cpu.getReg, Flags.shiftCount, Cpu.undefBit, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip, live]
  rw [step_sub_reg_imm .q .rcx 1 shifted]
  simp (config := {decide := true}) [step, Cpu.stopped, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Flags.shiftCount, Cpu.undefBit, Cpu.writeOperand, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Value.writeView_q,
    Value.trunc_q, Flags.subResult, BitVec.add_assoc, live]

attribute [local irreducible] execute

theorem reverse_data (s : Cpu) (live : s.ms = none) :
    let out := execute reverseData s
    out.regs.get .rax = s.regs.get .rax >>> (1 : Nat) ∧
      out.regs.get .r15 = appendBit (s.regs.get .rax) (s.regs.get .r15) ∧
      out.regs.get .rcx = s.regs.get .rcx - 1#64 ∧
      out.rip = s.rip + 16#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
      ∀ r : GPR, r ≠ .rax → r ≠ .r15 → r ≠ .rcx → r ≠ .rdx → out.regs.get r = s.regs.get r := by
  let copied := execute maskLow s
  let accumulated := step appendLow copied
  obtain ⟨copyRegs, copyPC, copyMem, copyLive⟩ := mask_low s live
  obtain ⟨appRegs, appPC, appMem, appLive⟩ := append_low copied copyLive
  obtain ⟨regs, pc, memory, active⟩ := shift_count accumulated appLive
  have seq : execute reverseData s = execute shiftCount accumulated := by
    rw [phase_partition, execute_append, execute_append]
    have one : execute [appendLow] copied = step appendLow copied := by simp [execute]
    rw [one]
  change copied.regs = _ at copyRegs
  change copied.rip = _ at copyPC
  change accumulated.regs = _ at appRegs
  change accumulated.rip = _ at appPC
  rw [seq]
  dsimp only
  rw [regs, pc, appPC, copyPC]
  refine ⟨?_, ?_, ?_, ?_, memory.trans (appMem.trans copyMem), active, ?_⟩
  · rw [appRegs, copyRegs]
    simp
  · rw [appRegs, copyRegs, append_bit_add]
    simp (config := {decide := true}) [Regs.get_set_ne, BitVec.add_comm]
  · rw [appRegs, copyRegs]
    simp
  · rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro r a b c d
    rw [appRegs, copyRegs]
    simp [Regs.get_set_ne, Ne.symm a, Ne.symm b, Ne.symm c, Ne.symm d]

end Crypto.KzgBitReversal.X86_64
