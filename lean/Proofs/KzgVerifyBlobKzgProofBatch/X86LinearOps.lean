import Proofs.KzgVerifyBlobKzgProofBatch.LinearFrame
import Proofs.KzgCellChallenge.X86Domain
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 65000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

def offset : Linear → Nat
  | .proofs => 809
  | .products => 936
  | .differences => 1390
def call (l : Linear) : Call := (offset l + 62,"crypto_kzg_g1_lincomb",-6448)
def gap (l : Linear) : BitVec 64 := BitVec.ofNat 64 (l.result - 524288)

open Calculate (move shift)
open Crypto.Kzg.CellChallenge.X86_64 (storeQ)
def point (l : Linear) : Val := if l = .differences then 48 else 8
def scalar (l : Linear) : Val := if l = .products then 40 else 32
def fetch (l : Linear) : List Instr := [
  leaWord .rdi .r14 (BitVec.ofNat 64 l.result) 7,
  loadWord .rsi .rsp (point l) 5,loadWord .rdx .rsp (scalar l) 5,move .rcx .r13,loadWord .r8 .rsp 64 5]
def store : List Instr := [storeQ .r8 .rcx 0 3,shift .rcx 5,
  ⟨.bin .add .q (.reg .rcx) (.imm 37160),7⟩,storeQ .r8 .rcx 8 4]
def arrange : List Instr := [move .r9 .rdi,move .rdi .rsi,move .rsi .rdx,move .rdx .r8,
  leaWord .rcx .r8 8 4,move .r8 .r9]
def ops (l : Linear) := fetch l ++ store ++ arrange

theorem linked (l : Linear) (adx : Bool) {p : Placement} (profile : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) (offset l) (ops l) = true ∧ call l ∈ Calls.calls adx := by
  have all : (Calls.profiles adx).all (fun q =>
      Block.checkSequence (Calls.bytes adx q) (offset l) (ops l)) = true := by
    cases adx <;> cases l <;> decide +kernel
  exact ⟨List.all_eq_true.mp all p profile,by cases adx <;> cases l <;> decide +kernel⟩

#print axioms linked
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.LinearArgs
