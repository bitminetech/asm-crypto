import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeSlots

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Records (Context Events)


open Crypto.BlsXmd.RISCV64 (add ld)
open Crypto.RISCV64 (Width)


theorem finish_effect (s : CPU) :
    let t := execute finish s
    Keep s t ∧ t.pc = s.pc + 18#64 ∧
    t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 ∧ t.reg 27 = s.reg 27 ∧ t.reg 8 = s.reg 8 ∧
    t.reg 24 = 0 ∧
    t.mem = s.mem.write64 (s.reg 2 + 32#64)
      (s.reg 5 + 160#64 * s.reg 23 + 88#64) := by
  simp (config := {decide := true}) [Keep,finish,store,advance,execute,add,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]
  all_goals simp [BitVec.ofNat_mul]

#print axioms finish_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
