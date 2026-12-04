import Proofs.KzgBitReversal.X86Control
import Proofs.KzgBitReversal.X86ScanBit

namespace Crypto.KzgBitReversal.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

private theorem clear_state (s : Cpu) (r : GPR) (live : s.ms = none) :
    let out := step (clear r) s
    out.regs = s.regs.set r 0#64 ∧ out.rip = s.rip + 3#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp [clear, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Value.writeView, Value.trunc,
    wellFormed2, Operand.isMem]

private def entryMoves : List Instr := [move .rbx .rdi, move .rbp .rsi, move .r12 .rdx]
private theorem setup_partition : setup = entryMoves ++ [bsr, clear .r14] := rfl

private theorem entry_moves (s : Cpu) (live : s.ms = none) :
    let out := execute entryMoves s
    out.regs = ((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12 (s.regs.get .rdx) ∧
      out.rip = s.rip + 9#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp (config := {decide := true}) [entryMoves, move, execute, step_mov_reg_reg, Live, Cpu.getReg,
    Value.trunc_q, Value.writeView_q, Regs.get_set_ne, BitVec.add_assoc, live]

set_option maxRecDepth 8192 in
theorem setup_effect (s : Cpu) (bits : Nat) (fits : bits < 64) (live : s.ms = none)
    (length : s.regs.get .rsi = BitVec.ofNat 64 (2 ^ bits)) :
    let out := execute setup s
    out.regs = (s.regs |>.set .rbx (s.regs.get .rdi) |>.set .rbp (s.regs.get .rsi)
      |>.set .r12 (s.regs.get .rdx) |>.set .r13 (BitVec.ofNat 64 bits) |>.set .r14 0#64) ∧
    out.rip = s.rip + 16#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  let copied := execute entryMoves s
  let scanned := step bsr copied
  obtain ⟨regs, pc, memory, running⟩ := entry_moves s live
  have power : copied.regs.get .rbp = BitVec.ofNat 64 (2 ^ bits) := by
    rw [regs]
    simpa (config := {decide := true}) [Regs.get_set_ne] using length
  obtain ⟨bitsRegs, bitsPC, bitsMem, bitsLive⟩ := bsr_effect copied bits fits running power
  obtain ⟨clearRegs, clearPC, clearMem, finalLive⟩ := clear_state scanned .r14 bitsLive
  have serial : execute setup s = step (clear .r14) scanned := by
    rw [setup_partition, execute_append]
    rfl
  rw [serial]
  dsimp only
  refine ⟨?_, ?_, clearMem.trans (bitsMem.trans memory), finalLive⟩
  · rw [clearRegs, bitsRegs, regs]
  · rw [clearPC, bitsPC, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem reverse_setup (s : Cpu) (live : s.ms = none) :
    let out := execute setupReverse s
    out.regs = ((s.regs.set .rax (s.regs.get .r14)).set .r15 0#64).set .rcx (s.regs.get .r13) ∧
      out.rip = s.rip + 9#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  let copied := step (move .rax .r14) s
  let cleared := step (clear .r15) copied
  have copy : copied = {s with regs := s.regs.set .rax (s.regs.get .r14), rip := s.rip + 3#64} := by
    simp [copied, move, step_mov_reg_reg, Live, Cpu.getReg, Value.trunc_q, Value.writeView_q, live]
  have copiedLive : copied.ms = none := by rw [copy]; exact live
  obtain ⟨regs, pc, memory, active⟩ := clear_state copied .r15 copiedLive
  change (step (move .rcx .r13) cleared).regs = _ ∧ (step (move .rcx .r13) cleared).rip = _ ∧
    (step (move .rcx .r13) cleared).mem = _ ∧ (step (move .rcx .r13) cleared).ms = _
  change cleared.regs = _ at regs
  change cleared.rip = _ at pc
  change cleared.mem = _ at memory
  change cleared.ms = none at active
  unfold move
  rw [step_mov_reg_reg _ _ _ active]
  simp (config := {decide := true}) [active, Cpu.getReg, Value.trunc_q,
    Value.writeView_q, regs, pc, memory, copy, Regs.get_set_ne, BitVec.add_assoc, live]

end Crypto.KzgBitReversal.X86_64
