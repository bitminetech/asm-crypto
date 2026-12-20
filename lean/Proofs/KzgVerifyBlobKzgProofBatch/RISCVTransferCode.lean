import Proofs.KzgVerifyImpl.RISCVCopyReplay
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDeltaPointStage

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Crypto.Kzg.VerifyImpl.RISCV64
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
  | .generator => 860
  | .one => 894
  | .proofs => 1044
  | .twist => 1132
  | .real => 1166

def body : Piece → Nat
  | .generator => 876
  | .one => 912
  | .proofs => 1062
  | .twist => 1148
  | .real => 1184

def stop : Piece → Nat
  | .generator => 894
  | .one => 930
  | .proofs => 1080
  | .twist => 1166
  | .real => 1202

def checked (p : Placement) (c : Piece) :=
  Placed.checkFragment p (body c) copyCycle

theorem linked (c : Piece) {p : Placement} (placed : p ∈ riscvShaCalls) :
    checked p c = true := by
  have all : (riscvShaCalls).all (fun q => checked q c) = true := by
    cases c <;> decide +kernel
  exact List.all_eq_true.mp all _ placed

theorem advance (c : Piece) : body c + ((chunk c).finish - (chunk c).body) = stop c := by
  cases c <;> decide

#print axioms linked
#print axioms advance
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Transport
