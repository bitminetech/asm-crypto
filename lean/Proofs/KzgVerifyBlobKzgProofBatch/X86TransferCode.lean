import Proofs.KzgVerifyImpl.X86CopyReplay
import Proofs.KzgVerifyBlobKzgProofBatch.X86DeltaPointStage

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Crypto.Kzg.VerifyImpl.X86_64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.BlsFp12Conjugate (copyWords)

inductive Piece where
  | generator | one | proofs | twist | real
  deriving DecidableEq

def chunk : Piece → Chunk
  | .generator => .generator
  | .one => .one
  | .proofs => .key
  | .twist => .h
  | .real => .realH

def start : Piece → Nat
  | .generator => 1069
  | .one => 1254
  | .proofs => 1472
  | .twist => 1783
  | .real => 2137

def body : Piece → Nat
  | .generator => 1086
  | .one => 1268
  | .proofs => 1484
  | .twist => 1801
  | .real => 2152

def stop : Piece → Nat
  | .generator => 1254
  | .one => 1314
  | .proofs => 1736
  | .twist => 2137
  | .real => 2198

def checked (adx : Bool) (p : Placement) (c : Piece) :=
  checkFragmentIn (Calls.bytes adx p) (body c) (chunk c).ops

theorem linked (c : Piece) (adx : Bool) {p : Placement} (placed : p ∈ Calls.profiles adx) :
    checked adx p c = true := by
  have all : (Calls.profiles adx).all (fun q => checked adx q c) = true := by
    cases adx <;> cases c <;> decide +kernel
  exact List.all_eq_true.mp all _ placed

theorem advance (c : Piece) : body c + ((chunk c).finish - (chunk c).body) = stop c := by
  cases c <;> decide

#print axioms linked
#print axioms advance
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Transport
