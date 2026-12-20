import Proofs.KzgVerifyBlobKzgProofBatch.X86EvalStage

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


open Crypto.Baseline (Region Address)

structure RowTrace where
  first : List (Crypto.X86_64.Event)
  commitment : List (Crypto.X86_64.Event)
  gate : List (Crypto.X86_64.Event) := []
  parseArgs : List (Crypto.X86_64.Event) := []
  parse : List (Crypto.X86_64.Event) := []
  parsed : List (Crypto.X86_64.Event) := []
  challengeArgs : List (Crypto.X86_64.Event) := []
  challenge : List (Crypto.X86_64.Event) := []
  evalArgs : List (Crypto.X86_64.Event) := []
  evaluation : List (Crypto.X86_64.Event) := []
  last : List (Crypto.X86_64.Event) := []
  proof : List (Crypto.X86_64.Event) := []

def prepareLog (eval : Bool) (p : Placement) (_base : Address) (s : Cpu) :=
  fullLog eval p s

inductive Body (img : Challenge.X86_64.Image) (l : Layout) (proofs : Region)
    (p : Placement) (base k : Address) (b : Blob) (c proof : Bytes48)
    (adx : Bool) (auth : Authority) (s : Cpu) : RowTrace → Cpu → Check → Prop where
  | commitment {u first point}
      (run : Validate.Stage (l.row.point l.commitments false) p base adx auth s first point u)
      (read : (l.row.point l.commitments false).read (Crypto.X86_64.byteView s.mem) = c)
      (bad : u.regs.get .rax ≠ 0) :
      Body img l proofs p base k b c proof adx auth s
        {first := first, commitment := point} u .commitment
  | parse {u t first point args body}
      (start : Parse.AfterPoint l.row p base adx auth l.commitments s first point u)
      (read : (l.row.point l.commitments false).read (Crypto.X86_64.byteView s.mem) = c)
      (run : Parse.Stage l.row p base adx auth (Reject.next .commitment base u) args body t)
      (input : inputVector (n := 4096) (Reject.next .commitment base u).mem l.row.source.base = b)
      (bad : t.regs.get .rax ≠ 0) :
      Body img l proofs p base k b c proof adx auth s
        {first := first, commitment := point, gate := Reject.passLog .commitment base u,
         parseArgs := args, parse := body} t .parse
  | proofPoint {decoded parsed hashed t u first point args body logHash logEval last check}
      {hashAuth evaluation : Authority}
      (prep : Prepared img l p base k b c adx auth hashAuth evaluation s decoded parsed hashed first point args body logHash)
      (evalBound : List.length logEval ≤ Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages.evalLimit adx)
      (evaluationRun : Evaluate.X86_64.BlobRun prep.eval.invoke.invoke t logEval)
      (run : Validate.Stage (l.row.point proofs true) p base adx auth t last check u)
      (data : (l.row.point proofs true).read (Crypto.X86_64.byteView t.mem) = proof) :
      Body img l proofs p base k b c proof adx auth s
        {first := first, commitment := point, gate := Reject.passLog .commitment base decoded,
         parseArgs := args, parse := body, parsed := Reject.passLog .parse base parsed,
         challengeArgs := prepareLog false p base (Reject.next .parse base parsed), challenge := logHash,
         evalArgs := prepareLog true p base hashed, evaluation := logEval, last := last, proof := check} u .proof

variable {img : Challenge.X86_64.Image} {l : Layout} {proofs : Region} {p : Placement}
  {base k : Address} {b : Blob} {c proof : Bytes48} {adx : Bool} {auth : Authority} {s u : Cpu} {es : RowTrace} {which : Check}

theorem Body.checked (h : Body img l proofs p base k b c proof adx auth s es u which) :
    u.rip = base + BitVec.ofNat 64 (x86Failure which).pc ∧
    (u.regs.get .rax = 0 → which = .proof) ∧
    Checked l.row b c proof (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) (branch which (u.regs.get .rax)) := by
  cases h with
  | commitment run read bad =>
    refine ⟨run.post.1,fun eq => False.elim (bad eq),?_⟩
    rw [branch,if_neg bad]
    exact .commitment (run.column read).1 bad
  | parse start read run input bad =>
    obtain ⟨pos,value,_⟩ := run.post input
    refine ⟨pos,fun eq => False.elim (bad eq),?_⟩
    rw [branch,if_neg bad]
    exact .parse (start.decode read).1 value bad
  | proofPoint prep _ evaluationRun run data =>
    exact ⟨run.post.1,fun _ => rfl,prep.check evaluationRun run data⟩

theorem Body.status (h : Body img l proofs p base k b c proof adx auth s es u which)
    (v : l.row.Valid) (bad : u.regs.get .rax ≠ 0) :
    u.regs.get .rax = which.raw := by
  cases h with
  | commitment run read fail =>
    have result := (run.column read).1
    obtain ⟨_,_,raw⟩ := result.outcome.resolve_left (by rintro ⟨_,_,z,_⟩;exact fail z)
    exact raw
  | parse start read run input fail =>
    exact ((run.post input).2.1.result.resolve_left (fun ok => fail ok.1)).1
  | proofPoint prep _ evaluationRun run data =>
    obtain ⟨value,frame⟩ := run.column data
    have result := (prep.result evaluationRun).finish v value frame
    exact (result.resolve_right (fun ok => bad ok.1)).1

#print axioms Body.checked
#print axioms Body.status
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
