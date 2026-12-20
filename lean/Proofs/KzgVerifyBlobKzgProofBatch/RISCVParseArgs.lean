import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointCall

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.AES128CTR.RISCV64.Op (core)

def ops : List Op :=
  [mov 12 21,ins (.slli 10 24 17),ins (.add 10 10 18) 2,ins (.auipc 11 4096),add 11 11 778]
def call : Call := (214,"crypto_kzg_blob_to_poly",-5344)

theorem linked {p : Placement} (placed : p ∈ riscvShaCalls) :
    PointArgs.check p 198 (ops.map core) = true ∧ call ∈ riscvCalls := by
  have all : riscvShaCalls.all (fun q => PointArgs.check q 198 (ops.map core)) = true := by
    decide +kernel
  exact ⟨List.all_eq_true.mp all p placed,by decide +kernel⟩

theorem effect (s : CPU) :
    let t := execute ops s
    t.reg 10 = (s.reg 24 <<< 17) + s.reg 18 ∧ t.reg 11 = s.pc + 4882#64 ∧
    t.reg 12 = s.reg 21 ∧ t.pc = s.pc + 16#64 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [execute,ops,add,mov,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem same_trace (s t : CPU) (pc : s.pc = t.pc) : observations ops s = observations ops t := by
  simp (config := {decide := true}) [observations,ops,add,mov,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,pc]

#print axioms linked
#print axioms effect
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Parse
