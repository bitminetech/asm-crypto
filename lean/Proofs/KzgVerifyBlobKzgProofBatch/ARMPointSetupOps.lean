import Proofs.KzgVerifyBlobKzgProofBatch.ARMPointProfiles
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

inductive Kind where
  | mul | delta | packet
  deriving DecidableEq

def offset : Kind → Nat
  | .mul => 984
  | .delta => 1000
  | .packet => 1224
def size : Kind → Nat
  | .mul => 12
  | .delta => 24
  | .packet => 20
def call : Kind → Call
  | .mul => GeneratorMul.call
  | .delta => PointAdd.call false
  | .packet => PointAdd.call true

def ops : Kind → List Instr
  | .mul => [.addSubImm .W64 .ADD .x0 .x28 464 false,
    .addSubImm .W64 .ADD .x1 .x28 0 false,.addSubImm .W64 .ADD .x2 .x28 608 false]
  | .delta => [.ldr .W64 .X64 false .x9 (.Offset .sp 0),
    .moveWide .W64 .MOVZ .x10 144 0,.dataProc3 .W64 .MADD .x0 .x26 .x10 .x9,
    .addSubImm .W64 .ADD .x1 .x28 608 false,.ldr .W64 .X64 false .x9 (.Offset .sp 48),
    .dataProc3 .W64 .MADD .x2 .x26 .x10 .x9]
  | .packet => [.addSubImm .W64 .ADD .x0 .x23 128 true,.addSubImm .W64 .ADD .x0 .x0 352 false,
    .addSubImm .W64 .ADD .x1 .x23 128 true,.addSubImm .W64 .ADD .x1 .x1 208 false,
    .addSubImm .W64 .ADD .x2 .x28 440 false]

def checked (p : Placement) (kind : Kind) :=
  checkStraightLine (Calls.program p) (offset kind) (ops kind)

theorem linked (kind : Kind) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checked p kind = true ∧ call kind ∈ arm64Calls := by
  have all : arm64ShaCalls.all (fun q => checked q kind) = true := by cases kind <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases kind <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointSetup
