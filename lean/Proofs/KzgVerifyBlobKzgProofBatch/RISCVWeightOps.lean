import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def offset (products : Bool) : Nat := if products then 740 else 650
def size (products : Bool) : Nat := if products then 16 else 18
def call (products : Bool) : Call := (offset products + size products,"crypto_kzg_fr_mul",-10144)

def ops (products : Bool) : List Op :=
  if products then
    [ins (.slli 6 24 5),ins (.load .double 12 2 8) 2,ins (.add 12 12 6) 2,
     ins (.add 10 27 6),ins (.load .double 11 2 0) 2,ins (.add 11 11 6) 2]
  else [ins (.slli 12 17 5),ins (.add 12 12 24) 2,add 10 12 (-32#64),
    lift (.lui 5 524288),ins (.add 11 21 5)]

theorem linked (products : Bool) {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (offset products) ((ops products).map core) = true ∧ call products ∈ riscvCalls := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (offset products) ((ops products).map core)) = true := by cases products <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases products <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.WeightArgs
