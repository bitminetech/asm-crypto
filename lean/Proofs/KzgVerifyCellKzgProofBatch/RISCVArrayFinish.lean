import Proofs.KzgVerifyCellKzgProofBatch.RISCVArrayScalars

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays

open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (add li ins lift)

def lastMemory (s : CPU) :=
  let m := s.mem.write64 (s.reg 2 + 80#64)
    (s.reg 5 + 2160#64 * s.reg 24 + 112#64)
  m.write64 (s.reg 2 + 88#64) 0

theorem finish_effect (s : CPU) :
    let t := execute finish s
    Keep s t ∧ t.pc = s.pc + 22#64 ∧
    t.reg 25 = 0 ∧
    t.mem = lastMemory s := by
  simp (config := {decide := true}) [Keep,finish,store,advance,execute,add,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc,lastMemory]
  all_goals simp [BitVec.ofNat_mul]

#print axioms finish_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Arrays
