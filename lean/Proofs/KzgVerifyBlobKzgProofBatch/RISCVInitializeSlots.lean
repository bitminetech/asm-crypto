import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeStrides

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


def slotMem (s : CPU) :=
  let m1 := s.mem.write64 (s.reg 2 + 0#64) (s.reg 8 + s.reg 7)
  let m2 := m1.write64 (s.reg 2 + 8#64) (s.reg 8 + s.reg 7 + s.reg 7)
  let m3 := m2.write64 (s.reg 2 + 16#64) (s.reg 8 + s.reg 7 + s.reg 7 + s.reg 7)
  let m4 := m3.write64 (s.reg 2 + 24#64) (s.reg 8 + s.reg 7 + s.reg 7 + s.reg 7 + s.reg 6)
  m4

theorem slots_effect (s : CPU) :
    let t := execute slots s
    Keep s t ∧ t.mem = slotMem s ∧ t.pc = s.pc + 18#64 ∧
    t.reg 5 = s.reg 8 + s.reg 7 + s.reg 7 + s.reg 7 + s.reg 6 ∧
    t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 ∧ t.reg 27 = s.reg 27 ∧ t.reg 8 = s.reg 8 := by
  simp (config := {decide := true}) [Keep,slots,store,advance,slotMem,execute,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.store,CPU.advance,CPU.write,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms slots_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
