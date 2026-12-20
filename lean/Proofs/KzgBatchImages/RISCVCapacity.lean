import Proofs.KzgBatchImages.WordCapacity
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCode
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCode
import Proofs.BlsXmd.RISCVProgram

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.BatchImages.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (ld ins br lift)
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.Kzg.BatchResult (required)

def guardOps (n scratch : Reg) (relative : Addr) : List Op :=
  [ins (.slli 5 n 13), lift (.lui 6 2097152), ins (.add 5 5 6) 2,
    ld 6 scratch 0, br .ltu 6 5 relative]

theorem guard_image :
    ((KzgVerifyBlobKzgProofBatch.Image.riscvInstructions.drop 18).take 5).mapM decodeChunk =
      some ((guardOps 23 21 1224).map Crypto.AES128CTR.RISCV64.Op.core) ∧
    ((KzgRecoverCellsAndKzgProofs.Image.riscvInstructions.drop 20).take 5).mapM decodeChunk =
      some ((guardOps 0 20 1080).map Crypto.AES128CTR.RISCV64.Op.core) := by decide +kernel

def count (s : CPU) (blob : Bool) := if blob then s.reg 23 else 0#64
def capacity (s : CPU) (blob : Bool) := s.mem.read64 (s.reg (if blob then 21 else 20))

def prepared (s : CPU) (blob : Bool) :=
  let u := (s.put 5 (count s blob <<< 13)).put 6 2097152#64
  let t := u.put 5 ((count s blob <<< 13) + 2097152#64)
  {t with pc := s.pc + 10#64}

def ops (blob : Bool) :=
  if blob then guardOps 23 21 1224 else guardOps 0 20 1080

theorem prepare (s : CPU) (blob : Bool) :
    execute ((ops blob).take 3) s = prepared s blob := by
  cases blob <;> simp (config := {decide := true}) [execute, ops, prepared, guardOps, count, ins,
    lift, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, BitVec.add_assoc, CPU.advance, CPU.put, CPU.reg]

theorem finish (u : CPU) (blob : Bool) :
    let t := execute ((ops blob).drop 3) u
    t.pc = u.pc + (if (capacity u blob).toNat < (u.reg 5).toNat then
      (if blob then 1228#64 else 1084#64) else 8#64) ∧ t.mem = u.mem := by
  cases blob <;> simp (config := {decide := true}) [execute, ops, guardOps, capacity, ld, br, ins,
    lift, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Width.load, BitVec.add_assoc, Crypto.RISCV64.Branch.taken, BitVec.ult,
    CPU.advance, CPU.put, CPU.reg]
  all_goals split <;> simp_all

theorem guard_effect (s : CPU) (blob : Bool) (fits : BlobCount (count s blob)) :
    let t := execute (ops blob) s
    t.pc = s.pc + (if (capacity s blob).toNat < required (count s blob).toNat
      then (if blob then 1238#64 else 1094#64) else 18#64) ∧ t.mem = s.mem := by
  have h : execute (ops blob) s = execute ((ops blob).drop 3) (execute ((ops blob).take 3) s) := by
    cases blob <;> rfl
  dsimp only
  rw [h, prepare]
  obtain ⟨pc,mem⟩ := finish (prepared s blob) blob
  have c : capacity (prepared s blob) blob = capacity s blob := by
    cases blob <;> simp (config := {decide := true}) [capacity, prepared, CPU.put, CPU.reg]
  have n : (prepared s blob).reg 5 = (count s blob <<< 13) + 2097152#64 := by
    simp (config := {decide := true}) [prepared, CPU.put, CPU.reg]
  rw [pc, c, n, required_word _ fits, show (prepared s blob).pc = s.pc + 10#64 from rfl]
  refine ⟨?_,mem⟩
  rw [BitVec.add_assoc]
  split <;> cases blob <;> rfl

#print axioms guard_image
#print axioms guard_effect

end Crypto.Kzg.BatchImages.RISCV64
