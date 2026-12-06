import Proofs.BlsG2Add.RISCVFillPath

set_option autoImplicit false
set_option maxRecDepth 14500
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_put reg_zero reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (runDecoded)

def initializedZero (s : CPU) := runDecoded zeroSetup s
def initializedOne (s : CPU) := execute oneSetup s
def initializedSelection (s : CPU) := execute selectionSetup s

theorem zero_setup (s : CPU) :
    let t := initializedZero s
    t.mem = s.mem ∧ t.pc = s.pc+14#64 ∧ t.reg 24#5 = s.reg 2#5+288#64 ∧
    t.reg 30#5 = s.reg 2#5+288#64 ∧ t.reg 7#5 = 36#64 ∧ t.reg 20#5 = ~~~(s.reg 20#5) := by
  simp [initializedZero,zeroSetup,aesOps,imm,move,scalar,runDecoded,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,reg_put,reg_zero,reg_advance,pc_put,pc_advance,BitVec.xor_allOnes,
    show s.reg 0#5 = 0#64 from reg_zero s,BitVec.add_assoc]

  change s.reg 20#5 ^^^ BitVec.allOnes 64 = ~~~(s.reg 20#5)
  exact BitVec.xor_allOnes

theorem one_setup (s : CPU) :
    let t := initializedOne s
    t.mem = s.mem ∧ t.pc = s.pc+16#64 ∧
    t.reg 14#5 = s.pc+BitVec.ofInt 64 (riscvMontgomeryOneDelta-548) ∧
    t.reg 15#5 = s.reg 24#5 ∧ t.reg 12#5 = 6#64 := by
  simp [initializedOne,oneSetup,imm,move,scalar,execute,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    reg_put,reg_zero,reg_advance,pc_put,pc_advance,show s.reg 0#5 = 0#64 from reg_zero s,
    BitVec.add_assoc]
  rfl

theorem selection_setup (s : CPU) :
    let t := initializedSelection s
    t.mem = s.mem ∧ t.pc = s.pc+18#64 ∧ t.reg 10#5 = s.reg 21#5 ∧ t.reg 11#5 = s.reg 20#5 ∧
    t.reg 14#5 = s.reg 23#5 ∧ t.reg 15#5 = s.reg 22#5 ∧ t.reg 29#5 = s.reg 2#5 ∧
    t.reg 28#5 = s.reg 2#5+768#64 ∧ t.reg 30#5 = 36#64 := by
  simp [initializedSelection,selectionSetup,imm,move,scalar,execute,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    reg_put,reg_zero,reg_advance,pc_put,pc_advance,show s.reg 0#5 = 0#64 from reg_zero s,BitVec.add_assoc]

end Crypto.BlsG2Add.RISCV64
