import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceCanonResult
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DeltaArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

def offset (first : Bool) : Nat := if first then 1026 else 1050
def size (first : Bool) : Nat := if first then 19 else 14
def call (first : Bool) : Call := if first then Negate.call else Canonical.call

def plus (d : GPR) : Instr := ⟨.bin .add .q (.reg d) (.reg .rax),3⟩
def ops (first : Bool) : List Instr :=
  if first then [Calculate.shift .rax 5,loadWord .rdi .rsp 24 5,plus .rdi,leaWord .rsi .r14 524784 7]
  else [leaWord .rdi .r14 524784 7,leaWord .rsi .r14 524320 7]

theorem linked (first adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (offset first) (ops first) = true ∧ call first ∈ Calls.calls adx := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (offset first) (ops first)) = true := by
    cases adx <;> cases first <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases adx <;> cases first <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DeltaArgs
