import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPointProfiles
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

inductive Kind where
  | mul | delta | packet
  deriving DecidableEq

def offset : Kind → Nat
  | .mul => 930
  | .delta => 944
  | .packet => 1100
def size : Kind → Nat
  | .mul => 10
  | .delta => 20
  | .packet => 28
def call : Kind → Call
  | .mul => GeneratorMul.call
  | .delta => PointAdd.call false
  | .packet => PointAdd.call true

def ops : Kind → List Op
  | .mul => [add 10 18 464,mov 11 18,add 12 18 608]
  | .delta => [li 5 144 4,.mul false 6 24 5,ins (.add 10 25 6),add 11 18 608,
    ins (.load .double 12 2 16) 2,ins (.add 12 12 6) 2]
  | .packet => [lift (.lui 5 524288),add 5 5 352,ins (.add 10 21 5),
    lift (.lui 5 524288),add 5 5 208,ins (.add 11 21 5),add 12 24 440]

theorem linked (kind : Kind) {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (offset kind) ((ops kind).map core) = true ∧ call kind ∈ riscvCalls := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (offset kind) ((ops kind).map core)) = true := by cases kind <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases kind <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointSetup
