import Proofs.KzgVerifyBlobKzgProofBatch.X86PointProfiles
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointSetup
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

inductive Kind where
  | mul | delta | packet
  deriving DecidableEq

def offset : Kind → Nat
  | .mul => 1314
  | .delta => 1340
  | .packet => 1756
def size : Kind → Nat
  | .mul => 21
  | .delta => 34
  | .packet => 22
def call : Kind → Call
  | .mul => GeneratorMul.call
  | .delta => PointAdd.call false
  | .packet => PointAdd.call true

def plus (d : GPR) : Instr := ⟨.bin .add .q (.reg d) (.reg .rax),3⟩
def ops : Kind → List Instr
  | .mul => [leaWord .rdi .r14 524784 7,leaWord .rsi .r14 524320 7,leaWord .rdx .r14 524928 7]
  | .delta => [loadWord .rax .rsp 80 5,⟨.imulr .q .rax (.reg .rax) (some 144),7⟩,
    loadWord .rdi .rsp 0 4,plus .rdi,leaWord .rsi .r14 524928 7,loadWord .rdx .rsp 48 5,plus .rdx]
  | .packet => [leaWord .rdi .r14 524640 7,leaWord .rsi .r14 524496 7,leaWord .rdx .r12 440 8]

theorem linked (kind : Kind) (adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (offset kind) (ops kind) = true ∧ call kind ∈ Calls.calls adx := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (offset kind) (ops kind)) = true := by
    cases adx <;> cases kind <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases adx <;> cases kind <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PointSetup
