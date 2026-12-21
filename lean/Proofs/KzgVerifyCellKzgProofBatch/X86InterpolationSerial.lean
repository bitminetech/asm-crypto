import Proofs.KzgVerifyCellKzgProofBatch.X86Flow
import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodeSerial
import Proofs.KzgInterpolate.X86Equal

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 10000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
open Crypto.Baseline (BorrowScope Address Authority KeepsBorrowed)
open X86
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (Held)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native (platform)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs (stationary serial)

variable {b : Val} {a : Authority} {s t : Cpu} {sc : BorrowScope} {tick : Nat} {e : Log}

theorem reverseSerial {bytes : List (Array UInt8)}
    (run : Crypto.KzgBitReversal.X86_64.ScheduledExecution bytes b a (stationary sc) tick s e t) :
    ∃ ops, Crypto.KzgBitReversal.X86_64.Replay bytes b a s ops e t := by
  induction run with
  | nil => exact ⟨_,.nil _⟩
  | step live fetched form obs grants _ ih =>
    obtain ⟨_,rest⟩ := ih
    exact ⟨_,.step live fetched form obs grants rest⟩

theorem mulSerial
    (run : Crypto.Kzg.FrMul.X86_64.ScheduledExecution b a (stationary sc) tick s e t) :
    ∃ ops, Crypto.Kzg.FrMul.X86_64.Replay b a s ops e t := by
  induction run with
  | nil => exact ⟨_,.nil _⟩
  | step live fetched form obs grants _ ih =>
    obtain ⟨_,rest⟩ := ih
    exact ⟨_,.step live fetched form obs grants rest⟩

theorem addSerial {bytes : List (Array UInt8)}
    (run : Crypto.P256.ModAdd.X86_64.ScheduledExecution bytes b a (stationary sc) tick s e t) :
    ∃ ops, Crypto.P256.ModAdd.X86_64.Replay bytes b a s ops e t := by
  induction run with
  | nil => exact ⟨_,.nil _⟩
  | step live fetched form obs grants _ ih =>
    obtain ⟨_,rest⟩ := ih
    exact ⟨_,.step live fetched form obs grants rest⟩

theorem subSerial {bytes : List (Array UInt8)}
    (run : Crypto.Kzg.FrSub.X86_64.ScheduledExecution bytes b a (stationary sc) tick s e t) :
    ∃ ops, Crypto.Kzg.FrSub.X86_64.Replay bytes b a s ops e t := by
  induction run with
  | nil => exact ⟨_,.nil _⟩
  | step live fetched form obs grants _ ih =>
    obtain ⟨_,rest⟩ := ih
    exact ⟨_,.step live fetched form obs grants rest⟩

theorem rootSerial
    (run : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedSchedule b a (stationary sc) tick s e t) :
    Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedReplay b a s e t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form grants _ ih => exact .step live fetched form grants ih

theorem powSerial
    (run : Crypto.Kzg.FrPow.X86_64.LinkedSchedule b a (stationary sc) tick s e t) :
    Crypto.Kzg.FrPow.X86_64.LinkedReplay b a s e t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form grants _ ih => exact .step live fetched form grants ih

theorem shiftSerial
    (run : Crypto.Kzg.ShiftVals.X86_64.LinkedSchedule b a (stationary sc) tick s e t) :
    Crypto.Kzg.ShiftVals.X86_64.LinkedReplay b a s e t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form grants _ ih => exact .step live fetched form grants ih

theorem fftSerial {adx : Bool}
    (run : Crypto.Kzg.Fft.X86_64.Schedule adx b a (stationary sc) tick s e t) :
    Crypto.Kzg.Fft.X86_64.Walk adx b a s e t := by
  induction run with
  | main path => exact .main (serial path)
  | reversal path => obtain ⟨_,p⟩ := reverseSerial path; exact .reversal p
  | mul path => obtain ⟨_,p⟩ := mulSerial path; exact .mul p
  | add path => obtain ⟨_,p⟩ := addSerial path; exact .add p
  | sub path => obtain ⟨_,p⟩ := subSerial path; exact .sub p
  | append _ _ l r => exact .append l r

#print axioms reverseSerial
#print axioms mulSerial
#print axioms addSerial
#print axioms subSerial
#print axioms rootSerial
#print axioms powSerial
#print axioms shiftSerial
#print axioms fftSerial
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
