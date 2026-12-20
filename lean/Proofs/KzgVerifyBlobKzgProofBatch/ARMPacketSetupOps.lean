import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketFlipSite
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)

inductive Kind where
  | flip | check
  deriving DecidableEq

def offset : Kind → Nat
  | .flip => 1208
  | .check => 1408
def size : Kind → Nat
  | .flip => 12
  | .check => 16
def call : Kind → Call
  | .flip => (1220,"crypto_bls_g2_neg",-32000)
  | .check => (1424,"crypto_bls_pairing_check",-12976)

def ops : Kind → List Instr
  | .flip => [.addSubImm .W64 .ADD .x1 .x28 152 false,
    .addSubImm .W64 .ADD .x0 .x19 288 true,.addSubImm .W64 .ADD .x0 .x0 288 false]
  | .check => [move .x0 .x28,.addSubImm .W64 .ADD .x1 .x23 128 true,
    .addSubImm .W64 .ADD .x1 .x1 1512 false,move .x2 .x24]

def checked (p : Placement) (kind : Kind) :=
  checkStraightLine (Calls.program p) (offset kind) (ops kind)

theorem linked (kind : Kind) {p : Placement} (profile : p ∈ arm64ShaCalls) :
    checked p kind = true ∧ call kind ∈ arm64Calls := by
  have all : arm64ShaCalls.all (fun q => checked q kind) = true := by cases kind <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases kind <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketSetup
