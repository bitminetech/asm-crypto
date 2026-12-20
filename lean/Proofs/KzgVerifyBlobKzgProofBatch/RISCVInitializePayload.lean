import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeStep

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


theorem payload_effect (s : CPU) :
    let t := execute payload s
    t.reg 2 = s.reg 2 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 11 + s.mem.read64 (s.reg 11 + 8#64) ∧
    t.reg 19 = s.reg 12 + s.mem.read64 (s.reg 12 + 8#64) ∧
    t.reg 20 = s.reg 13 + s.mem.read64 (s.reg 13 + 8#64) ∧
    t.reg 21 = s.reg 21 + 8#64 ∧
    t.reg 22 = s.reg 22 ∧
    t.reg 23 = s.reg 23 ∧
    t.pc = s.pc + 26#64 ∧
    t.mem = s.mem := by
  simp (config := {decide := true}) [payload,pointer,execute,ld,add,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms payload_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
