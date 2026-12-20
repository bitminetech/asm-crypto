import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcWrites
import Proofs.KzgVerifyBlobKzgProofBatch.RowStep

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


structure HashStart (img : Challenge.ARM64.Image) (l : Layout) (p : Placement) (base k : BitVec 64) (b : Blob) (c : Bytes48)
    (s : State) : Prop where
  start : Start false l p base s
  stack : s.sp = k
  ready : Crypto.Kzg.VerifyBlobKzgProofBatch.Hash.Ready l k 512
  site : Challenge.ARM64.BlobVerifierSite img (target p (call false) base) (launch false p base s)
  data : Data l b c (launch false p base s).mem

variable {l : Layout} {p : Placement} {base : BitVec 64} {s t : State} {k : BitVec 64} {b : Blob} {c : Bytes48}
variable {img : Challenge.ARM64.Image}

theorem HashStart.invoke (h : HashStart img l p base k b c s) :
    Hash.Site img (target p (call false) base) l k b c (launch false p base s) := by
  obtain ⟨_,pos,_,args,_,header,live⟩ := h.start.challenge
  rw [h.stack] at args
  exact ⟨args,h.ready,h.site,pos,live,header.length,h.data⟩

theorem HashStart.pair (h : HashStart img l p base k b c s)
    (g : HashStart img l p base k b c t) :
    ∃ u v es, Challenge.ARM64.BlobRun h.invoke.invoke u es ∧ Challenge.ARM64.BlobRun g.invoke.invoke v es := by
  apply h.invoke.pair g.invoke
  exact h.start.challenge.2.2.1.trans g.start.challenge.2.2.1.symm

theorem HashStart.output (h : HashStart img l p base k b c s)
    {es} (run : Challenge.ARM64.BlobRun h.invoke.invoke t es) :
    t.pc = link 4 (call false) base ∧
    l.row.Writes .zs s.mem t.mem ∧
    Crypto.ChaCha20.readBytes t.mem l.row.z.base 32 = Challenge.referenceBytes b c := by
  obtain ⟨_,_,lr,_,_,header,_⟩ := h.start.challenge
  obtain ⟨pos,_,value⟩ := h.invoke.value run
  exact ⟨pos.trans lr,header.then_writes (h.invoke.writes run),value⟩

structure EvalStart (l : Layout) (p : Placement) (base k : BitVec 64) (b : Blob) (c : Bytes48)
    (s : State) (m : Arm64.Memory) : Prop where
  start : Start true l p base s
  stack : s.sp = k
  room : 624 ≤ k.toNat
  aligned : (Evaluate.ARM64.layoutAt (launch true p base s)).low.toNat % 16 = 0
  away : (Evaluate.ARM64.layoutAt (launch true p base s)).area.Disjoint l.row.scratch
  site : Evaluate.ARM64.BlobEvalSite (target p (call true) base) (launch true p base s)
  parsed : l.row.Parsed b m 0
  hash : l.row.Writes .zs m s.mem
  bytes : Crypto.ChaCha20.readBytes s.mem l.row.z.base 32 = Challenge.referenceBytes b c

variable {m n : Arm64.Memory}

theorem EvalStart.invoke (h : EvalStart l p base k b c s m) :
    Evaluation.Site (target p (call true) base) l.row b c (launch true p base s) := by
  obtain ⟨_,pos,_,args,stk,header,live⟩ := h.start.evaluate
  refine ⟨h.start.valid,header.inputs h.start.valid h.parsed h.hash h.bytes,pos,args,?_,
    h.aligned,h.away,live,h.site⟩
  have stack : (launch true p base s).sp = k := stk.trans h.stack
  rw [stack]
  exact h.room

open Crypto.Kzg.Evaluate.ARM64 (BlobRun instructionBound)

theorem EvalStart.stack_eq (h : EvalStart l p base k b c s m) :
    (launch true p base s).sp = k :=
  h.start.evaluate.2.2.2.2.1.trans h.stack

theorem EvalStart.pair (h : EvalStart l p base k b c s m) (g : EvalStart l p base k b c t n) :
    ∃ u v es, BlobRun h.invoke.invoke u es ∧ BlobRun g.invoke.invoke v es ∧
      List.length es ≤ instructionBound ⟨h.invoke.invoke.localCPU⟩ :=
  h.invoke.pair g.invoke (h.stack_eq.trans g.stack_eq.symm)
    (h.start.evaluate.2.2.1.trans g.start.evaluate.2.2.1.symm)

theorem EvalStart.output (h : EvalStart l p base k b c s m) {es} (run : BlobRun h.invoke.invoke t es) :
    t.pc = link 4 (call true) base ∧
    l.row.Writes .ys s.mem t.mem ∧
    BatchInverse.residue t.mem l.row.y.base =
      FrInverse.encodeValue (l.row.evaluation.answer (launch true p base s).mem) := by
  obtain ⟨_,_,lr,_,_,header,_⟩ := h.start.evaluate
  exact ⟨(h.invoke.value run).1.trans lr,header.then_writes (h.invoke.writes run),
    (h.invoke.results run).2⟩

def EvalStart.through (h : EvalStart l p base k b c s m) {es} (run : BlobRun h.invoke.invoke t es)
    {initial decoded : Arm64.Memory}
    (point : VerifyBlobKzgProof.PointResult c (Column.cg.cell l.row.scratch l.row.count l.row.index).base decoded 0)
    (first : Limited l.row (Column.cg.cell l.row.scratch l.row.count l.row.index) initial decoded)
    (second : Limited l.row l.row.poly decoded m) :
    ThroughEval l.row b c initial t.mem :=
  ⟨decoded,m,s.mem,(launch true p base s).mem,point,first,h.parsed,second,h.bytes,h.hash,
    h.start.evaluate.2.2.2.2.2.1,(h.output run).2.2,(h.output run).2.1⟩

#print axioms EvalStart.stack_eq
#print axioms EvalStart.pair
#print axioms EvalStart.output
#print axioms EvalStart.through
#print axioms HashStart.invoke
#print axioms HashStart.pair
#print axioms HashStart.output
#print axioms EvalStart.invoke
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Calculate
