import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParseStage

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 24000000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)


open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations)
open PointArgs (Path)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

open EthLib.Cryptography.Kzg (Blob Bytes48 computeChallenge)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Data)
open Crypto.RISCV64.SailPort (Machine)


open Crypto.Kzg.BlobToPoly.RISCV64 (inputVector)

structure PrefixRun (l : Layout) (p : Placement) (base : BitVec 64) (b : Blob) (c : Bytes48)
    (s decoded parsed : CPU)
    (first : List (List Crypto.RISCV64.Access)) (point : List (KzgValidateG1.RISCV64.Event)) (args body : List (List Crypto.RISCV64.Access)) : Prop where
  commitment : Parse.AfterPoint l.row p base l.commitments s first point decoded
  key : (l.row.point l.commitments false).read s.mem = c
  parse : Parse.Stage l.row p base (Reject.next .commitment base decoded) args body parsed
  blob : inputVector (n := 4096) (Reject.next .commitment base decoded).mem l.row.source.base = b
  gate : Reject.Gate .parse p base parsed
  zero : parsed.reg 10#5 = 0

variable {l : Layout} {p : Placement} {base k : BitVec 64} {b : Blob} {c : Bytes48}
    {s decoded parsed hashed t : CPU} {first args body logHash : List (List Crypto.RISCV64.Access)} {point : List (KzgValidateG1.RISCV64.Event)} {machine : Machine}
    {img : Challenge.RISCV64.Image}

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

structure Prepared (img : Challenge.RISCV64.Image) (l : Layout) (p : Placement)
    (base k : BitVec 64) (b : Blob) (c : Bytes48)
    (machine : Machine) (s decoded parsed hashed : CPU)
    (first : List (List Crypto.RISCV64.Access)) (point : List (KzgValidateG1.RISCV64.Event))
    (args body logHash : List (List Crypto.RISCV64.Access)) : Prop where
  before : PrefixRun l p base b c s decoded parsed first point args body
  challenge : HashStart img l p base k b c (Reject.next .parse base parsed)
  run : Challenge.RISCV64.BlobRun challenge.invoke.invoke hashed logHash
  start : Start true l p base hashed
  stack : hashed.reg 2#5 = k
  room : 800 ≤ k.toNat
  aligned : (Evaluate.RISCV64.layoutAt (launch true p base hashed)).low.toNat % 16 = 0
  away : (Evaluate.RISCV64.layoutAt (launch true p base hashed)).area.Disjoint l.row.scratch
  site : Evaluate.RISCV64.BlobEvalSite (target p (call true) base) (launch true p base hashed) machine

theorem Prepared.eval (h : Prepared img l p base k b c machine s decoded parsed hashed first point args body logHash) :
    EvalStart l p base k b c machine hashed (Reject.next .parse base parsed).mem := by
  obtain ⟨_,frame,bytes⟩ := h.challenge.output h.run
  exact ⟨h.start,h.stack,h.room,h.aligned,h.away,h.site,h.before.result.2.2.2,frame,bytes⟩

def Prepared.result (h : Prepared img l p base k b c machine s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.RISCV64.BlobRun h.eval.invoke.invoke t es) :
    ThroughEval l.row b c s.mem t.mem :=
  h.eval.through run h.before.result.1 h.before.result.2.1 h.before.result.2.2.1

theorem Prepared.check (h : Prepared img l p base k b c machine s decoded parsed hashed first point args body logHash)
    {es} (run : Evaluate.RISCV64.BlobRun h.eval.invoke.invoke t es)
    {proofs : Crypto.Baseline.Region} {a z} {u : CPU} {proof : Bytes48}
    (last : Validate.Stage (l.row.point proofs true) p base t a z u)
    (data : (l.row.point proofs true).read t.mem = proof) :
    Checked l.row b c proof s.mem u.mem (branch .proof (u.reg 10#5)) := by
  have out := last.column data
  exact .proof (h.result run) out.1 out.2

#print axioms PrefixRun.result
#print axioms Prepared.eval
#print axioms Prepared.result
#print axioms Prepared.check
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
