import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializePayload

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


def Keep (s t : CPU) :=
  t.reg 2 = s.reg 2 ∧
  t.reg 9 = s.reg 9 ∧
  t.reg 18 = s.reg 18 ∧
  t.reg 19 = s.reg 19 ∧
  t.reg 20 = s.reg 20 ∧
  t.reg 21 = s.reg 21 ∧
  t.reg 22 = s.reg 22 ∧
  t.reg 23 = s.reg 23

theorem Keep.trans {s t u : CPU} (h : Keep s t) (g : Keep t u) : Keep s u := by
  unfold Keep at *
  grind

theorem strides_effect (s : CPU) :
    let t := execute strides s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 32#64 ∧
    t.reg 25 = s.reg 21 + 532480#64 ∧
    t.reg 26 = s.reg 21 + 532480#64 + s.reg 23 * 144#64 ∧
    t.reg 27 = s.reg 21 + 532480#64 + s.reg 23 * 144#64 + s.reg 23 * 144#64 ∧
    t.reg 8 = s.reg 21 + 532480#64 + s.reg 23 * 144#64 + s.reg 23 * 144#64 + (s.reg 23 <<< 5) ∧
    t.reg 6 = s.reg 23 * 144#64 ∧
    t.reg 7 = s.reg 23 <<< 5 := by
  simp (config := {decide := true}) [strides,Keep,execute,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]
  simp [BitVec.ofNat_mul]

#print axioms Keep.trans
#print axioms strides_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
