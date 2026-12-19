import Proofs.BlsEthFastAggregateVerify.RISCVScan
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64.Empty

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.RISCV64 (CPU Addr Width reg_put reg_advance reg_zero pc_put pc_advance)

open Crypto.BlsG2Uncompress.RISCV64 (tailValue)
open Stages (insn)

def prefixOps : List Op := [insn (.load .byte 5 12 0) 4,.xorImmediate 7 5 192]
def publish : List Op := [insn (.or 5 5 7) 4,.setIfZero 5 5,insn (.store .double 5 14 0) 4]
def blockOps := prefixOps ++ tailScan ++ publish

theorem block_checked : checkFragment 90 blockOps = true := by decide +kernel

def prefixState (s : CPU) := execute prefixOps s
def emitted (s : CPU) := execute publish s

theorem prefix_effect (s : CPU) :
    (prefixState s).reg 7#5 = headDiff s.mem (s.reg 12#5) ∧
    (prefixState s).pc = s.pc + 8 ∧ (prefixState s).mem = s.mem ∧
    ∀ r : BitVec 5, r ≠ 5 → r ≠ 7 → (prefixState s).reg r = s.reg r := by
  simp (config := {decide := true}) [prefixState, prefixOps, headDiff, execute, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Width.load, reg_put, pc_put, pc_advance, reg_advance, BitVec.add_assoc]
  all_goals intros; simp_all; exact fun _ => (reg_zero s).symm

theorem publish_effect (s : CPU) :
    (emitted s).mem = s.mem.write64 (s.reg 14#5) (if (s.reg 5#5 ||| s.reg 7#5) = 0 then 1 else 0) ∧
    (emitted s).pc = s.pc + 12 ∧
    ∀ r : BitVec 5, r ≠ 5 → (emitted s).reg r = s.reg r := by
  simp (config := {decide := true}) [emitted, publish, execute, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Width.store, reg_put, pc_put, pc_advance, reg_advance,
    Crypto.RISCV64.reg_write,Crypto.RISCV64.pc_write,Crypto.RISCV64.memory_write,BitVec.add_assoc]
  all_goals intros; simp_all; exact fun _ => (reg_zero s).symm

#print axioms block_checked
#print axioms prefix_effect
#print axioms publish_effect

end Crypto.BlsEthFastAggregateVerify.RISCV64.Empty
