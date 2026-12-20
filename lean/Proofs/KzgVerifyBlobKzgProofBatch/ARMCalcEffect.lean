import Proofs.KzgVerifyBlobKzgProofBatch.RowWrites
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHashPair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMEvalPair

import Proofs.KzgVerifyBlobKzgProofBatch.CallerWork
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcStart

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 4300000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash
open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (stackRegion regionSlice)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Kzg.Challenge.ARM64
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout Ready Data reads writes Buffers)

open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages (hash_scalar)

variable {image : Challenge.ARM64.Image} {base k : BitVec 64} {l : Layout}
  {b cBlob : Blob} {c other : Bytes48} {s t u : State}

open Crypto.BlsMillerLoop (Stack)
variable {caller : Caller.Layout} {v : Input} {frame : Stack}

theorem Site.effect (h : Site image base l k b c s) {events} (run : BlobRun h.invoke u events)
    (space : Caller.Space caller v frame)
    (scratch : l.row.scratch = caller.scratch v)
    (fits : 512 ≤ frame.depth) (stack : k = frame.child) :
    Caller.Effect caller v frame s.mem u.mem := by
  apply space.work h.ready.blob scratch fits
  intro p away _ temp out _
  rw [← stack] at away
  have no : ¬(scope image base s).exclusive p := by
    rintro ⟨r,hr,y⟩
    rcases h.args.writes r hr with rfl|rfl|rfl
    · exact out y
    · exact temp (l.inside h.ready.blob p y)
    · exact away y
  exact run.frame p no

#print axioms Site.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Hash

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation
open Arm64 (State)
open Crypto.Baseline (Authority)
open Crypto.Kzg.Evaluate.ARM64
open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)

variable {base : BitVec 64} {r : BlobRow} {b : Blob} {c : Bytes48} {s t : State}

open Crypto.BlsMillerLoop (Stack)
variable {caller : Caller.Layout} {v : Input} {frame : Stack}

theorem Site.effect (h : Site base r b c s) {es} (run : BlobRun h.invoke t es)
    (space : Caller.Space caller v frame)
    (scratch : r.scratch = caller.scratch v)
    (fits : 624 ≤ frame.depth) (stack : s.sp = frame.child) :
    Caller.Effect caller v frame s.mem t.mem := by
  apply space.work h.valid scratch fits
  intro p away _ temp _ out
  rw [← stack] at away
  have no : ¬((layoutAt s).area.Contains p ∨ (request s).writable p) := by
    rw [h.req,Evaluate.Request.writable]
    rintro (stack|scratch|dest)
    · exact away stack
    · exact temp scratch
    · exact out dest
  exact run.outside p no

#print axioms Site.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Evaluation

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

variable {eval : Bool} {l : Layout} {p : Placement} {base : BitVec 64} {s t : State}
open Crypto.BlsMillerLoop (Stack)
variable {caller : Caller.Layout} {v : Input} {frame : Stack}

theorem Start.effect (h : Start eval l p base s)
    (space : Caller.Space caller v frame)
    (scratch : l.row.scratch = caller.scratch v) :
    Caller.Effect caller v frame s.mem (launch eval p base s).mem := by
  apply space.work h.valid scratch (Nat.zero_le _)
  intro q _ _ off _ _
  cases eval
  · obtain ⟨path,pos,lr,info,stack,mem,alive⟩ := Calculate.challenge base s h.profile h.pc h.code h.live h.read h.literal h.write h.after h.frame
    rw [mem]
    exact Caller.tempOutside h.valid _ _ q off
  · obtain ⟨path,pos,lr,info,stack,mem,alive⟩ := Calculate.evaluate base s h.profile h.pc h.code h.live h.read h.literal h.write h.after h.frame
    rw [mem]
    exact Caller.tempOutside h.valid _ _ q off

#print axioms Start.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
