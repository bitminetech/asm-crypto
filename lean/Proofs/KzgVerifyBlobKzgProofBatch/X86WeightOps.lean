import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

def offset (products : Bool) : Nat := if products then 895 else 773
def size (products : Bool) : Nat := if products then 28 else 23
def call (products : Bool) : Call := (offset products + size products,"crypto_kzg_fr_mul",-11376)

def plus (d : GPR) : Instr := ⟨.bin .add .q (.reg d) (.reg .rax),3⟩
def ops (products : Bool) : List Instr :=
  [Calculate.shift .rax 5,loadWord .rdx .rsp (if products then 40 else 32) 5,plus .rdx] ++
  (if products then [loadWord .rdi .rsp 16 5,plus .rdi,loadWord .rsi .rsp 32 5,plus .rsi]
   else [leaWord .rdi .rdx (-32#64) 4,leaWord .rsi .r14 524288 7])

theorem linked (products adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (offset products) (ops products) = true ∧ call products ∈ Calls.calls adx := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (offset products) (ops products)) = true := by
    cases adx <;> cases products <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases adx <;> cases products <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.WeightArgs
