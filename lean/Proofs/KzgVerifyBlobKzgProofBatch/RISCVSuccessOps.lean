import Proofs.KzgVerifyBlobKzgProofBatch.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success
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
def status : List Op := [ins (.addi 2 2 (-48#64)) 2,li 10 0]
def ops := status ++ leave .blob
def cpu (s : CPU) := execute ops s
def log (s : CPU) := observations (ops.map lower) s

def checked (p : Placement) := Placed.checkFragment p 1242 (ops.map lower)

theorem placed {p : Placement} (placed : p ∈ riscvShaCalls) :
    checked p = true := by
  have all : (riscvShaCalls).all (checked) = true := by decide +kernel
  exact List.all_eq_true.mp all p placed

theorem reported (s : CPU) :
    let u := execute status s
    u.reg 10 = 0 ∧ u.mem = s.mem ∧ u.reg 2 = s.reg 2 - 48#64 ∧ u.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [status,execute,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem length (s : CPU) : (log s).length = 17 := rfl

#print axioms placed
#print axioms reported
#print axioms length
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success
