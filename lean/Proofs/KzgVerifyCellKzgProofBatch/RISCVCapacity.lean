import Proofs.KzgVerifyCellKzgProofBatch.RISCVCode
import Proofs.KzgVerifyCellKzgProofBatch.Capacity
import Proofs.BlsXmd.RISCVProgram

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (ld ins br lift)
open Crypto.KzgVerifyCellKzgProofBatch.Image (riscvInstructions)
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.Kzg.BatchResult (required)

def guardOps : List Op :=
  [ld 6 22 0, ins (.srli 6 6 13), ins (.addi 5 24 256), br .ltu 6 5 1308]

theorem guard_image :
    ((riscvInstructions.drop 22).take 4).mapM decodeChunk =
      some (guardOps.map Crypto.AES128CTR.RISCV64.Op.core) := by decide +kernel

def capacity (s : CPU) := s.mem.read64 (s.reg 22)

def checked (s : CPU) :=
  let t := (s.put 6 (capacity s >>> 13)).put 5 (s.reg 24 + 256)
  {t with pc := s.pc + if (capacity s).toNat < required (s.reg 24).toNat then 1320#64 else 16#64}

theorem guard_effect (s : CPU) (fits : CountFits (s.reg 24)) : execute guardOps s = checked s := by
  have test := capacity_test (capacity s) (s.reg 24) fits
  unfold checked
  simp only [← test]
  simp (config := {decide := true}) [execute, guardOps, capacity, ld, br, ins, lift, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, BitVec.add_assoc, Crypto.RISCV64.Branch.taken, BitVec.ult,
    CPU.advance, CPU.put, CPU.reg]
  all_goals split <;> simp_all

#print axioms guard_image
#print axioms guard_effect

end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64
