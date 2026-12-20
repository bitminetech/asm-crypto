import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointCall
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPlaced

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def offset (eval : Bool) : Nat := if eval then 268 else 222
def call (eval : Bool) : Call :=
  if eval then (296,"crypto_kzg_evaluate",-2576) else (264,"crypto_kzg_challenge",-4176)
def capacity (eval : Bool) : BitVec 64 := if eval then 393216 else 131240

def ops (eval : Bool) : List Op :=
  if eval then [ins (.slli 13 24 5),ins (.add 13 13 8) 2,mov 11 21,ins (.slli 10 24 5),
    ins (.add 10 10 27) 2,lift (.lui 5 131072),ins (.add 12 21 5),
    lift (.lui 14 393216),ins (.store .double 14 12 0) 2]
  else [ins (.slli 13 24 5),ins (.add 13 13 27) 2,ins (.slli 10 24 17),ins (.add 10 10 18) 2,
    li 5 48 4,.mul false 11 24 5,ins (.add 11 11 19) 2,lift (.lui 5 131072),ins (.add 12 21 5),
    lift (.lui 5 131072),add 5 5 168,ins (.store .double 5 12 0)]

theorem linked (eval : Bool) {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (offset eval) ((ops eval).map core) = true ∧ call eval ∈ riscvCalls := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (offset eval) ((ops eval).map core)) = true := by cases eval <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases eval <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
