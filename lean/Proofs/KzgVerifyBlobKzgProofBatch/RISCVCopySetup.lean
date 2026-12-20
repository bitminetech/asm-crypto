import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCopyTrace

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr Reg Instruction Width)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.AES128CTR.RISCV64.Op (core)

def offset (proof : Bool) : Nat := if proof then 536 else 476
def size (proof : Bool) : Nat := if proof then 20 else 14
def source (proof : Bool) : Reg := if proof then 20 else 19
def index (proof : Bool) (s : CPU) := if proof then s.mem.read64 (s.reg 2 + 40) else s.reg 17
def ops (proof : Bool) : List Op :=
  (if proof then [add 24 24 64,ins (.load .double 17 2 40) 2] else []) ++
  [li 5 48 4,.mul false 14 17 5,ins (.add 14 14 (source proof)) 2,li 15 48 4]

theorem linked (proof : Bool) {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (offset proof) ((ops proof).map core) = true := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (offset proof) ((ops proof).map core)) = true := by cases proof <;> decide +kernel
  exact List.all_eq_true.mp all p profile

theorem effect (proof : Bool) (s : CPU) :
    let u := execute (ops proof) s
    u.reg 14#5 = index proof s * 48#64 + s.reg (source proof) ∧
    u.reg 24#5 = s.reg 24 + (if proof then 64#64 else 0#64) ∧ u.reg 15#5 = 48#64 ∧
    u.pc = s.pc + BitVec.ofNat 64 (size proof) ∧ u.reg 2 = s.reg 2 ∧ u.mem = s.mem := by
  cases proof <;> simp (config := {decide := true}) [execute,ops,index,source,size,
    add,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]
  all_goals simp [BitVec.ofNat_mul]

theorem same_trace (proof : Bool) (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (ops proof) s = observations (ops proof) t := by
  simp [CPU.reg] at sp
  cases proof <;> simp (config := {decide := true}) [observations,ops,add,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,sp]

#print axioms linked
#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy.Setup
