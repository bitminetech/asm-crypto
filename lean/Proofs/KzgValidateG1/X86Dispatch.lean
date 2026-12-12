import Proofs.KzgValidateG1.X86Image
import Proofs.KzgValidateG1.Reference

set_option maxRecDepth 16000

namespace Crypto.KzgValidateG1.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Uncompress.X86_64 (tailScan scanned_infinity_bytes)

def tailDecision : List Instr := [tailTest, tailBranch]

structure TailRouted (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.regs.get .rax = 0 then 9#64 else 9#64 + 0xb6#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem tail_route (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 9#64 + 0xb6#64) = true) :
    TailRouted s (execute tailDecision s) := by
  let mid := step tailTest s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.ne.eval mid.flags = !(s.regs.get .rax == 0#64) := by
    simp [mid, tailTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]
  obtain ⟨pos, regs, mem, alive, flag⟩ := facts
  have branchTarget : canonical (mid.rip + (6#64 + 0xb6#64)) = true := by
    have same : mid.rip + (6#64 + 0xb6#64) = s.rip + 9#64 + 0xb6#64 := by rw [pos]; bv_omega
    rw [same]; exact target
  have branchTarget' : canonical (mid.rip + 188#64) = true := by simpa using branchTarget
  change TailRouted s (step tailBranch mid)
  by_cases zero : s.regs.get .rax = 0#64
  · have transition : step tailBranch mid = {mid with rip := mid.rip + 6#64} := by
      simp [tailBranch, step, Cpu.stopped, alive, flag, zero, Cpu.setRipChecked, Cpu.setRip, Op.lockIllegal]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    simp [zero, pos, BitVec.add_assoc]
  · have transition : step tailBranch mid = {mid with rip := mid.rip + (6#64 + 0xb6#64)} := by
      simp [tailBranch, step, Cpu.stopped, alive, flag, zero, Cpu.setRipChecked, Cpu.setRip,
        Op.lockIllegal, branchTarget, branchTarget', BitVec.add_assoc]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    rw [pos]
    simp [zero, BitVec.add_assoc]

theorem tail_scan_agrees (s : Cpu) (live : s.ms = none) :
    (execute tailScan s).regs.get .rax = 0#64 ↔
      EthLib.Cryptography.Bls.tailAllZero
        (EthLib.Base.packBytes (Crypto.BlsG1Uncompress.ARM64.readMemoryBytes
          (Crypto.X86_64.byteView s.mem) (s.regs.get .rbx))) 1 = true :=
  scanned_infinity_bytes s live

def headerDecision : List Instr := [headerCompare, headerBranch]

structure HeaderRouted (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.mem.readSize .b (s.regs.get .rbx) = 192
                 then 9#64 else 9#64 + 0xe4#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem header_route (s : Cpu) (live : s.ms = none)
    (readable : canonical (s.regs.get .rbx) = true)
    (target : canonical (s.rip + 9#64 + 0xe4#64) = true) :
    HeaderRouted s (execute headerDecision s) := by
  let mid := step headerCompare s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.ne.eval mid.flags = !(s.mem.readSize .b (s.regs.get .rbx) == 192#64) := by
    simp [mid, headerCompare, fromReg, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip,
      Cpu.readMem, Ea.addr, Ea.offset, Cc.eval, Flags.sub,
      Flags.fromResult, Value.isZero, Oracle.draw, readable]
    let byte := s.mem.read (s.regs.get .rbx)
    have check : ∀ n : Fin 256,
        let value := BitVec.ofNat 8 n.val |>.zeroExtend 64
        Value.trunc .b (Flags.subResult .b value (Value.trunc .b (-64#64))) = 0#64 ↔
          value = 192#64 := by decide +kernel
    have exactByte := check ⟨byte.toNat, byte.isLt⟩
    simpa [Mem.readSize, Size.bytes, Mem.readN, byte, BitVec.zeroExtend] using exactByte
  obtain ⟨pos, regs, mem, alive, flag⟩ := facts
  have branchTarget : canonical (mid.rip + (6#64 + 0xe4#64)) = true := by
    rw [pos]
    simpa [BitVec.add_assoc] using target
  have branchTarget' : canonical (mid.rip + 234#64) = true := branchTarget
  change HeaderRouted s (step headerBranch mid)
  by_cases accepted : s.mem.readSize .b (s.regs.get .rbx) = 192#64
  · have transition : step headerBranch mid = {mid with rip := mid.rip + 6#64} := by
      simp [headerBranch, step, Cpu.stopped, alive, flag, accepted, Cpu.setRipChecked, Cpu.setRip, Op.lockIllegal]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    simp [accepted, pos, BitVec.add_assoc]
  · have transition : step headerBranch mid = {mid with rip := mid.rip + (6#64 + 0xe4#64)} := by
      simp [headerBranch, step, Cpu.stopped, alive, flag, accepted, Cpu.setRipChecked, Cpu.setRip,
        Op.lockIllegal, branchTarget, branchTarget', BitVec.add_assoc]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    rw [pos]
    simp [accepted, BitVec.add_assoc]

end Crypto.KzgValidateG1.X86_64
