import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceCanonResult
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def offset (first : Bool) : Nat := if first then 836 else 850
def size (first : Bool) : Nat := if first then 10 else 6
def call (first : Bool) : Call := if first then Negate.call else Canonical.call

def ops (first : Bool) : List Op :=
  if first then [add 11 18 464,ins (.slli 10 24 5),ins (.add 10 10 8) 2]
  else [add 10 18 464,mov 11 18]

theorem linked (first : Bool) {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (offset first) ((ops first).map core) = true ∧ call first ∈ riscvCalls := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (offset first) ((ops first).map core)) = true := by cases first <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases first <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.DeltaArgs
