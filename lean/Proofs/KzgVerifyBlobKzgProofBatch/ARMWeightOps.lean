import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

def offset (products : Bool) : Nat := if products then 736 else 632
def size (products : Bool) : Nat := if products then 24 else 12
def call (products : Bool) : Call := (offset products + size products,"crypto_kzg_fr_mul",-9424)

def ops (products : Bool) : List Instr :=
  if products then
    [.ldr .W64 .X64 false .x9 (.Offset .sp 40),Calculate.indexed .x2 .x9,
     .ldr .W64 .X64 false .x9 (.Offset .sp 16),Calculate.indexed .x0 .x9,
     .ldr .W64 .X64 false .x9 (.Offset .sp 32),Calculate.indexed .x1 .x9]
  else [Calculate.indexed .x2 .x27,.addSubImm .W64 .SUB .x0 .x2 32 false,
    .addSubImm .W64 .ADD .x1 .x23 128 true]

def checked (p : Placement) (products : Bool) :=
  checkStraightLine (Calls.program p) (offset products) (ops products)

theorem linked (products : Bool) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checked p products = true ∧ call products ∈ arm64Calls := by
  have all : arm64ShaCalls.all (fun q => checked q products) = true := by cases products <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases products <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.WeightArgs
