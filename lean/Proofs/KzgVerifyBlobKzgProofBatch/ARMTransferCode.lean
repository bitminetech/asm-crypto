import Proofs.KzgVerifyImpl.ARMSetupReplay
import Proofs.KzgVerifyBlobKzgProofBatch.ARMDeltaPointStage

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 24000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Crypto.Kzg.VerifyImpl.ARM64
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
  | .generator => 888
  | .one => 948
  | .proofs => 1120
  | .twist => 1248
  | .real => 1356

def body : Piece → Nat
  | .generator => 900
  | .one => 960
  | .proofs => 1136
  | .twist => 1260
  | .real => 1368

def stop : Piece → Nat
  | .generator => 948
  | .one => 984
  | .proofs => 1208
  | .twist => 1356
  | .real => 1392

def checked (p : Placement) (c : Piece) :=
  Crypto.Poly1305.ARM64.checkStraightLine (Calls.program p) (body c) (chunk c).ops

theorem linked (c : Piece) {p : Placement} (placed : p ∈ arm64ShaCalls) :
    checked p c = true := by
  have all : (arm64ShaCalls).all (fun q => checked q c) = true := by
    cases c <;> decide +kernel
  exact List.all_eq_true.mp all _ placed

theorem advance (c : Piece) : body c + ((chunk c).finish - (chunk c).body) = stop c := by
  cases c <;> decide

#print axioms linked
#print axioms advance
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Transport
