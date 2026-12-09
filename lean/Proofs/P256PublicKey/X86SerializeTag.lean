import Proofs.P256PublicKey.X86SerializeBytes

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

def tagInstruction : Instr := ⟨.mov .b (.mem (fromReg .rbp 0)) (.imm 4), 4⟩

/-- The uncompressed-point tag is written at the public output pointer. -/
theorem tag_effect (s : Cpu) (live : s.ms = none) :
    step tagInstruction s = { s with
      mem := s.mem.write (s.regs.get .rbp) 4#8
      rip := s.rip + 4#64 } := by
  simp [tagInstruction, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setRip, fromReg, Ea.addr, Ea.offset,
    Mem.writeSize, Mem.writeN, Value.trunc, Size.bytes, Size.mask, BitVec.add_zero]

end Crypto.P256.PublicKey.X86_64
