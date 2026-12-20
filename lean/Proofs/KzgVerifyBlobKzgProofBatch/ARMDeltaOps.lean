import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceCanonResult
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def offset (first : Bool) : Nat := if first then 860 else 876
def size (first : Bool) : Nat := if first then 12 else 8
def call (first : Bool) : Call := if first then Negate.call else Canonical.call

def ops (first : Bool) : List Instr :=
  if first then
    [.ldr .W64 .X64 false .x9 (.Offset .sp 24),Calculate.indexed .x0 .x9,
      .addSubImm .W64 .ADD .x1 .x28 464 false]
  else [.addSubImm .W64 .ADD .x0 .x28 464 false,.addSubImm .W64 .ADD .x1 .x28 0 false]

def checked (p : Placement) (first : Bool) :=
  checkStraightLine (Calls.program p) (offset first) (ops first)

theorem linked (first : Bool) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checked p first = true ∧ call first ∈ arm64Calls := by
  have all : arm64ShaCalls.all (fun q => checked q first) = true := by cases first <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases first <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.DeltaArgs
