import Proofs.KzgVerifyBlobKzgProofBatch.X86ParseStage

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 40000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event linear)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)
open Crypto.Kzg.CellChallenge.X86_64 (Form observes supported supported_form eventsFor Ready word_linear)
open Crypto.ChaCha20.X86_64 (execute)

open Block (family replay_sequence)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Data)



open Crypto.Kzg.BlobToPoly.X86_64 (inputVector)

structure PrefixRun (l : Layout) (p : Placement) (base : BitVec 64) (b : Blob) (c : Bytes48)
    (adx : Bool) (auth : Authority) (s decoded parsed : Cpu)
    (first : List (Crypto.X86_64.Event)) (point : List (Crypto.X86_64.Event)) (args body : List (Crypto.X86_64.Event)) : Prop where
  commitment : Parse.AfterPoint l.row p base adx auth l.commitments s first point decoded
  key : (l.row.point l.commitments false).read (Crypto.X86_64.byteView s.mem) = c
  parse : Parse.Stage l.row p base adx auth (Reject.next .commitment base decoded) args body parsed
  blob : inputVector (n := 4096) (Reject.next .commitment base decoded).mem l.row.source.base = b
  gate : Reject.Gate .parse p base adx auth parsed
  zero : parsed.regs.get .rax = 0

variable {l : Layout} {p : Placement} {base k : BitVec 64} {b : Blob} {c : Bytes48}
    {s decoded parsed hashed t : Cpu} {first args body logHash : List (Crypto.X86_64.Event)} {point : List (Crypto.X86_64.Event)} {adx : Bool} {auth hashAuth evaluation : Authority}
    {img : Challenge.X86_64.Image}

theorem PrefixRun.result (h : PrefixRun l p base b c adx auth s decoded parsed first point args body) :
    let u := Reject.next .commitment base decoded
    let w := Reject.next .parse base parsed
    VerifyBlobKzgProof.PointResult c (Column.cg.cell l.row.scratch l.row.count l.row.index).base (Crypto.X86_64.byteView u.mem) 0 ∧
    Limited l.row (Column.cg.cell l.row.scratch l.row.count l.row.index) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) ∧
    Limited l.row l.row.poly (Crypto.X86_64.byteView u.mem) (Crypto.X86_64.byteView w.mem) ∧ l.row.Parsed b (Crypto.X86_64.byteView w.mem) 0 := by
  obtain ⟨key,written⟩ := h.commitment.decode h.key
  obtain ⟨_,poly,keep⟩ := h.parse.post h.blob
  rw [h.zero] at poly
  dsimp only
  rw [(h.gate.run h.zero).2.2]
  exact ⟨key,written,keep,poly⟩

structure Prepared (img : Challenge.X86_64.Image) (l : Layout) (p : Placement)
    (base k : BitVec 64) (b : Blob) (c : Bytes48)
    (adx : Bool) (auth : Authority) (hashAuth evaluation : Authority) (s decoded parsed hashed : Cpu)
    (first : List (Crypto.X86_64.Event)) (point : List (Crypto.X86_64.Event))
    (args body logHash : List (Crypto.X86_64.Event)) : Prop where
  before : PrefixRun l p base b c adx auth s decoded parsed first point args body
  challenge : HashStart img l p base k b c adx auth hashAuth (Reject.next .parse base parsed)
  run : Challenge.X86_64.BlobRun challenge.invoke.invoke hashed logHash
  start : Start true l p base adx auth hashed
  stack : hashed.regs.get .rsp - 8#64 = k
  room : 520 ≤ k.toNat
  aligned : (Evaluate.X86_64.layoutAt (launch true p base hashed)).low.toNat % 16 = 0
  away : (Evaluate.X86_64.layoutAt (launch true p base hashed)).area.Disjoint l.row.scratch
  site : Evaluate.X86_64.BlobEvalSite (target p (call true) base) (launch true p base hashed) adx evaluation

theorem Prepared.eval (h : Prepared img l p base k b c adx auth hashAuth evaluation s decoded parsed hashed first point args body logHash) :
    EvalStart l p base k b c adx auth evaluation hashed (Crypto.X86_64.byteView (Reject.next .parse base parsed).mem) := by
  obtain ⟨_,frame,bytes⟩ := h.challenge.output h.run
  exact ⟨h.start,h.stack,h.room,h.aligned,h.away,h.site,h.before.result.2.2.2,frame,bytes⟩

def Prepared.result (h : Prepared img l p base k b c adx auth hashAuth evaluation s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.X86_64.BlobRun h.eval.invoke.invoke t es) :
    ThroughEval l.row b c (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) :=
  h.eval.through run h.before.result.1 h.before.result.2.1 h.before.result.2.2.1

theorem Prepared.check (h : Prepared img l p base k b c adx auth hashAuth evaluation s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.X86_64.BlobRun h.eval.invoke.invoke t es)
    {proofs : Crypto.Baseline.Region} {a z} {u : Cpu} {proof : Bytes48}
    (last : Validate.Stage (l.row.point proofs true) p base adx auth t a z u)
    (data : (l.row.point proofs true).read (Crypto.X86_64.byteView t.mem) = proof) :
    Checked l.row b c proof (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) (branch .proof (u.regs.get .rax)) := by
  have out := last.column data
  exact .proof (h.result run) out.1 out.2

#print axioms PrefixRun.result
#print axioms Prepared.eval
#print axioms Prepared.result
#print axioms Prepared.check
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
