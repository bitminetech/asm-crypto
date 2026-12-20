import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcStart
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcWrites
import Proofs.KzgVerifyBlobKzgProofBatch.RowStep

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


structure HashStart (img : Challenge.X86_64.Image) (l : Layout) (p : Placement) (base k : BitVec 64) (b : Blob) (c : Bytes48)
    (adx : Bool) (rights : Authority) (child : Authority) (s : Cpu) : Prop where
  start : Start false l p base adx rights s
  stack : s.regs.get .rsp - 8#64 = k
  ready : Crypto.Kzg.VerifyBlobKzgProofBatch.Hash.Ready l k 568
  site : Challenge.X86_64.BlobVerifierSite img (target p (call false) base) (launch false p base s) child
  direction : (launch false p base s).flags.df = false
  data : Data l b c (Crypto.X86_64.byteView (launch false p base s).mem)

variable {l : Layout} {p : Placement} {base : BitVec 64} {adx : Bool} {rights other : Authority} {s t : Cpu} {k : BitVec 64} {b : Blob} {c : Bytes48}
variable {img : Challenge.X86_64.Image} {child alt : Authority}

theorem HashStart.invoke (h : HashStart img l p base k b c adx rights child s) :
    Hash.Site img (target p (call false) base) l k b c child (launch false p base s) := by
  obtain ⟨_,pos,_,args,header,live,_⟩ := h.start.challenge
  rw [h.stack] at args
  exact ⟨args,h.ready,h.site,pos,live,h.direction,header.length,h.data⟩

theorem HashStart.pair (h : HashStart img l p base k b c adx rights child s)
    (g : HashStart img l p base k b c adx other alt t) :
    ∃ u v es, Challenge.X86_64.BlobRun h.invoke.invoke u es ∧ Challenge.X86_64.BlobRun g.invoke.invoke v es := by
  apply h.invoke.pair g.invoke
  exact h.start.challenge.2.2.2.2.2.2.trans g.start.challenge.2.2.2.2.2.2.symm

theorem HashStart.output (h : HashStart img l p base k b c adx rights child s)
    {es} (run : Challenge.X86_64.BlobRun h.invoke.invoke t es) :
    t.rip = link 5 (call false) base ∧
    l.row.Writes .zs (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) ∧
    Crypto.ChaCha20.readBytes (Crypto.X86_64.byteView t.mem) l.row.z.base 32 = Challenge.referenceBytes b c := by
  obtain ⟨_,_,_,_,header,_,lr⟩ := h.start.challenge
  obtain ⟨pos,_,value⟩ := h.invoke.value run
  exact ⟨pos.trans lr,header.then_writes (h.invoke.writes run),value⟩

structure EvalStart (l : Layout) (p : Placement) (base k : BitVec 64) (b : Blob) (c : Bytes48)
    (adx : Bool) (rights : Authority) (child : Authority) (s : Cpu) (m : Arm64.Memory) : Prop where
  start : Start true l p base adx rights s
  stack : s.regs.get .rsp - 8#64 = k
  room : 520 ≤ k.toNat
  aligned : (Evaluate.X86_64.layoutAt (launch true p base s)).low.toNat % 16 = 0
  away : (Evaluate.X86_64.layoutAt (launch true p base s)).area.Disjoint l.row.scratch
  site : Evaluate.X86_64.BlobEvalSite (target p (call true) base) (launch true p base s) adx child
  parsed : l.row.Parsed b m 0
  hash : l.row.Writes .zs m (Crypto.X86_64.byteView s.mem)
  bytes : Crypto.ChaCha20.readBytes (Crypto.X86_64.byteView s.mem) l.row.z.base 32 = Challenge.referenceBytes b c

variable {m n : Arm64.Memory}

theorem EvalStart.invoke (h : EvalStart l p base k b c adx rights child s m) :
    Evaluation.Site (target p (call true) base) l.row b c adx child (launch true p base s) := by
  obtain ⟨_,pos,stk,args,header,live,_⟩ := h.start.evaluate
  refine ⟨h.start.valid,header.inputs h.start.valid h.parsed h.hash h.bytes,pos,args,?_,
    h.aligned,h.away,live,h.site⟩
  have stack : (launch true p base s).regs.get .rsp = k := stk.trans h.stack
  rw [stack]
  exact h.room

open Crypto.Kzg.Evaluate.X86_64 (BlobRun instructionBound)

theorem EvalStart.stack_eq (h : EvalStart l p base k b c adx rights child s m) :
    (launch true p base s).regs.get .rsp = k :=
  h.start.evaluate.2.2.1.trans h.stack

theorem EvalStart.pair (h : EvalStart l p base k b c adx rights child s m) (g : EvalStart l p base k b c adx other alt t n) :
    ∃ u v es, BlobRun h.invoke.invoke u es ∧ BlobRun g.invoke.invoke v es ∧
      List.length es ≤ instructionBound h.invoke.invoke :=
  h.invoke.pair g.invoke (h.stack_eq.trans g.stack_eq.symm)

theorem EvalStart.output (h : EvalStart l p base k b c adx rights child s m) {es} (run : BlobRun h.invoke.invoke t es) :
    t.rip = link 5 (call true) base ∧
    l.row.Writes .ys (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView t.mem) ∧
    BatchInverse.residue (Crypto.X86_64.byteView t.mem) l.row.y.base =
      FrInverse.encodeValue (l.row.evaluation.answer (Crypto.X86_64.byteView (launch true p base s).mem)) := by
  obtain ⟨_,_,_,_,header,_,lr⟩ := h.start.evaluate
  exact ⟨(h.invoke.value run).1.trans lr,header.then_writes (h.invoke.writes run),
    (h.invoke.results run).2⟩

def EvalStart.through (h : EvalStart l p base k b c adx rights child s m) {es} (run : BlobRun h.invoke.invoke t es)
    {initial decoded : Arm64.Memory}
    (point : VerifyBlobKzgProof.PointResult c (Column.cg.cell l.row.scratch l.row.count l.row.index).base decoded 0)
    (first : Limited l.row (Column.cg.cell l.row.scratch l.row.count l.row.index) initial decoded)
    (second : Limited l.row l.row.poly decoded m) :
    ThroughEval l.row b c initial (Crypto.X86_64.byteView t.mem) :=
  ⟨decoded,m,(Crypto.X86_64.byteView s.mem),(Crypto.X86_64.byteView (launch true p base s).mem),point,first,h.parsed,second,h.bytes,h.hash,
    h.start.evaluate.2.2.2.2.1,(h.output run).2.2,(h.output run).2.1⟩

#print axioms EvalStart.stack_eq
#print axioms EvalStart.pair
#print axioms EvalStart.output
#print axioms EvalStart.through
#print axioms HashStart.invoke
#print axioms HashStart.pair
#print axioms HashStart.output
#print axioms EvalStart.invoke
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate
