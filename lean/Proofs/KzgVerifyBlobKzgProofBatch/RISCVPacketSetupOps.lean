import Proofs.KzgVerifyBlobKzgProofBatch.RISCVPacketFlipSite
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

inductive Kind where
  | flip | check
  deriving DecidableEq

def offset : Kind → Nat
  | .flip => 1080
  | .check => 1220
def size : Kind → Nat
  | .flip => 16
  | .check => 18
def call : Kind → Call
  | .flip => (1096,"crypto_bls_g2_neg",-26160)
  | .check => (1238,"crypto_bls_pairing_check",-12496)

def ops : Kind → List Op
  | .flip => [add 11 24 152,lift (.lui 5 1179648),add 5 5 288,ins (.add 10 9 5)]
  | .check => [mov 10 24,lift (.lui 5 524288),add 5 5 1512,ins (.add 11 21 5),
    mov 12 22,add 2 2 48 2]

theorem linked (kind : Kind) {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p (offset kind) ((ops kind).map core) = true ∧ call kind ∈ riscvCalls := by
  have all : riscvShaCalls.all (fun q =>
      Placed.checkFragment q (offset kind) ((ops kind).map core)) = true := by cases kind <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases kind <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketSetup
