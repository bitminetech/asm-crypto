import Proofs.SHA512Blocks.BoundaryCode
import Proofs.Poly1305.RISCV64Init

namespace Crypto.SHA512Blocks

namespace ARM64

open Crypto.ARM64.Imported (runDecoded)

theorem countLoad_effect (s : Arm64.State)
    (readable : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    runDecoded [countLoad] s =
      (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x2))).advancePC := by
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at readable
  simp (config := {decide := true}) [countLoad, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized,
    Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, readable]

theorem statusWrite_effect (s : Arm64.State) :
    runDecoded [statusWrite] s = (s.writeReg64 .x0 0).advancePC := rfl

end ARM64

namespace X86_64

open X86

theorem countLoad_effect (s : Cpu) (live : s.ms = none) :
    step countLoad s =
      {s with regs := s.regs.set .rdx (s.mem.readSize .q (s.regs.get .rdx)), rip := s.rip + 3#64} := by
  simp [countLoad, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Value.writeView_q, Ea.addr, Ea.offset]

theorem statusWrite_effect (s : Cpu) (live : s.ms = none) :
    (step statusWrite s).regs.get .rax = 0 ∧ (step statusWrite s).mem = s.mem ∧
      (step statusWrite s).regs.get .rsp = s.regs.get .rsp ∧ (step statusWrite s).ms = none := by
  simp [statusWrite, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Value.trunc, Regs.get_set_ne]

end X86_64

namespace RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)

theorem countLoad_effect (s : CPU) :
    execute [countLoad] s = (s.advance 2).put 12#5 (s.mem.read64 (s.reg 12#5)) := by
  change (s.advance 2).put 12#5 (s.mem.read64 (s.reg 12#5 + 0#64)) = _
  rw [BitVec.add_zero]

theorem statusWrite_effect (s : CPU) :
    execute [statusWrite] s = (s.put 10#5 0).advance 2 := by
  rfl

end RISCV64

end Crypto.SHA512Blocks
