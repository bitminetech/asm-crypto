import Proofs.BlsAggregateKeys.RISCVSetup
import Proofs.BlsAggregateKeys.RISCVArgs
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)


def copyStart := [scalar (.addi 12 2 240) 2,scalar (.add 13 0 2) 2,scalar (.addi 14 2 144) 2]
def transfer := [scalar (.load .double 15 12 0) 2,scalar (.store .double 15 13 0) 2,
  scalar (.addi 12 12 8) 2,scalar (.addi 13 13 8) 2]
def testLimit := [scalar (.branch .ne 13 14 (-8)) 4]
def repeatWord := transfer ++ testLimit

theorem copy_bytes : copyNext = copyStart ++ repeatWord := by decide +kernel

theorem vector_start (s : CPU) :
    let t := execute copyStart s
    t.reg 12 = s.reg 2 + 240#64 ∧ t.reg 13 = s.reg 2 ∧ t.reg 14 = s.reg 2 + 144#64 ∧
    t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 ∧ t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧
    t.mem = s.mem ∧ t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [copyStart,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.sub_eq_add_neg]


theorem word_step (s : CPU) :
    let t := execute transfer s
    t.reg 12 = s.reg 12 + 8#64 ∧ t.reg 13 = s.reg 13 + 8#64 ∧ t.reg 14 = s.reg 14 ∧
    t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 ∧ t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧
    t.mem = s.mem.write64 (s.reg 13) (s.mem.read64 (s.reg 12)) ∧ t.pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [transfer,CPU.write,Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem limit_effect (s : CPU) :
    let t := execute testLimit s
    t.regs = s.regs ∧ t.mem = s.mem ∧
    t.pc = s.pc + if s.reg 13 = s.reg 14 then 4#64 else -8#64 := by
  by_cases h : s.regs[13] = s.regs[14]
  all_goals simp (config := {decide := true}) [testLimit,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,h,BitVec.add_assoc]

end Crypto.BlsAggregateKeys.RISCV64
