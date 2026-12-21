import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayOps

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays

open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (li ins lift)

def Keep (s t : CPU) :=
  t.reg 2 = s.reg 2 ∧
  t.reg 9 = s.reg 9 ∧
  t.reg 18 = s.reg 18 ∧
  t.reg 19 = s.reg 19 ∧
  t.reg 20 = s.reg 20 ∧
  t.reg 21 = s.reg 21 ∧
  t.reg 22 = s.reg 22 ∧
  t.reg 23 = s.reg 23 ∧
  t.reg 24 = s.reg 24

theorem Keep.trans {s t u : CPU} (h : Keep s t) (g : Keep t u) : Keep s u := by
  unfold Keep at *
  grind

theorem strides_effect (s : CPU) :
    let t := execute strides s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 22#64 ∧
    t.reg 5 = 278528#64 + s.reg 22 ∧
    t.reg 6 = s.reg 24 <<< 3 ∧
    t.reg 7 = s.reg 24 <<< 5 ∧
    t.reg 28 = 144#64 * s.reg 24 := by
  simp (config := {decide := true}) [strides,Keep,execute,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]
  all_goals try simp [BitVec.ofNat_mul]

#print axioms Keep.trans
#print axioms strides_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays
