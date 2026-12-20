import Proofs.KzgVerifyBlobKzgProofBatch.ARMParseStage

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)


open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Data)



open Crypto.Kzg.BlobToPoly.ARM64 (inputVector)

structure PrefixRun (l : Layout) (p : Placement) (base : BitVec 64) (b : Blob) (c : Bytes48)
    (s decoded parsed : State)
    (first : List (Crypto.ARM64.Imported.InstructionObservation)) (point : List (Crypto.ARM64.Imported.InstructionObservation)) (args body : List (Crypto.ARM64.Imported.InstructionObservation)) : Prop where
  commitment : Parse.AfterPoint l.row p base l.commitments s first point decoded
  key : (l.row.point l.commitments false).read s.mem = c
  parse : Parse.Stage l.row p base (Reject.next .commitment base decoded) args body parsed
  blob : inputVector (n := 4096) (Reject.next .commitment base decoded).mem l.row.source.base = b
  gate : Reject.Gate .parse p base parsed
  zero : parsed.readReg64 .x0 = 0

variable {l : Layout} {p : Placement} {base k : BitVec 64} {b : Blob} {c : Bytes48}
    {s decoded parsed hashed t : State} {first args body logHash : List (Crypto.ARM64.Imported.InstructionObservation)} {point : List (Crypto.ARM64.Imported.InstructionObservation)}
    {img : Challenge.ARM64.Image}

theorem PrefixRun.result (h : PrefixRun l p base b c s decoded parsed first point args body) :
    let u := Reject.next .commitment base decoded
    let w := Reject.next .parse base parsed
    VerifyBlobKzgProof.PointResult c (Column.cg.cell l.row.scratch l.row.count l.row.index).base u.mem 0 ∧
    Limited l.row (Column.cg.cell l.row.scratch l.row.count l.row.index) s.mem u.mem ∧
    Limited l.row l.row.poly u.mem w.mem ∧ l.row.Parsed b w.mem 0 := by
  obtain ⟨key,written⟩ := h.commitment.decode h.key
  obtain ⟨_,poly,keep⟩ := h.parse.post h.blob
  rw [h.zero] at poly
  dsimp only
  rw [(h.gate.run h.zero).2.2]
  exact ⟨key,written,keep,poly⟩

structure Prepared (img : Challenge.ARM64.Image) (l : Layout) (p : Placement)
    (base k : BitVec 64) (b : Blob) (c : Bytes48)
    (s decoded parsed hashed : State)
    (first : List (Crypto.ARM64.Imported.InstructionObservation)) (point : List (Crypto.ARM64.Imported.InstructionObservation))
    (args body logHash : List (Crypto.ARM64.Imported.InstructionObservation)) : Prop where
  before : PrefixRun l p base b c s decoded parsed first point args body
  challenge : HashStart img l p base k b c (Reject.next .parse base parsed)
  run : Challenge.ARM64.BlobRun challenge.invoke.invoke hashed logHash
  start : Start true l p base hashed
  stack : hashed.sp = k
  room : 624 ≤ k.toNat
  aligned : (Evaluate.ARM64.layoutAt (launch true p base hashed)).low.toNat % 16 = 0
  away : (Evaluate.ARM64.layoutAt (launch true p base hashed)).area.Disjoint l.row.scratch
  site : Evaluate.ARM64.BlobEvalSite (target p (call true) base) (launch true p base hashed)

theorem Prepared.eval (h : Prepared img l p base k b c s decoded parsed hashed first point args body logHash) :
    EvalStart l p base k b c hashed (Reject.next .parse base parsed).mem := by
  obtain ⟨_,frame,bytes⟩ := h.challenge.output h.run
  exact ⟨h.start,h.stack,h.room,h.aligned,h.away,h.site,h.before.result.2.2.2,frame,bytes⟩

def Prepared.result (h : Prepared img l p base k b c s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.ARM64.BlobRun h.eval.invoke.invoke t es) :
    ThroughEval l.row b c s.mem t.mem :=
  h.eval.through run h.before.result.1 h.before.result.2.1 h.before.result.2.2.1

theorem Prepared.check (h : Prepared img l p base k b c s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.ARM64.BlobRun h.eval.invoke.invoke t es)
    {proofs : Crypto.Baseline.Region} {a z} {u : State} {proof : Bytes48}
    (last : Validate.Stage (l.row.point proofs true) p base t a z u)
    (data : (l.row.point proofs true).read t.mem = proof) :
    Checked l.row b c proof s.mem u.mem (branch .proof (u.readReg64 .x0)) := by
  have out := last.column data
  exact .proof (h.result run) out.1 out.2

#print axioms PrefixRun.result
#print axioms Prepared.eval
#print axioms Prepared.result
#print axioms Prepared.check
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
