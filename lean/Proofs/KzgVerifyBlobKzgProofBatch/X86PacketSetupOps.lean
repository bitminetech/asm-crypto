import Proofs.KzgVerifyBlobKzgProofBatch.X86PacketFlipSite
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

inductive Kind where
  | flip | check
  deriving DecidableEq

def offset : Kind → Nat
  | .flip => 1736
  | .check => 2250
def size : Kind → Nat
  | .flip => 15
  | .check => 13
def call (adx : Bool) : Kind → Call
  | .flip => (1751,"crypto_bls_g2_neg",if adx then 17936 else 18048)
  | .check => (2263,"crypto_bls_pairing_check",-16352)

def ops : Kind → List Instr
  | .flip => [leaWord .rsi .r12 152 8,leaWord .rdi .rbx 1179936 7]
  | .check => [Calculate.move .rdi .r12,leaWord .rsi .r14 525800 7,Calculate.move .rdx .r15]

theorem linked (kind : Kind) (adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (offset kind) (ops kind) = true ∧ call adx kind ∈ Calls.calls adx := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (offset kind) (ops kind)) = true := by
    cases adx <;> cases kind <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases adx <;> cases kind <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketSetup
