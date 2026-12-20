import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcWrites
import Proofs.KzgVerifyBlobKzgProofBatch.RowStep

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

structure HashStart (img : Challenge.RISCV64.Image) (l : Layout) (p : Placement) (base k : BitVec 64) (b : Blob) (c : Bytes48)
    (s : CPU) : Prop where
  start : Start false l p base s
  stack : s.reg 2#5 = k
  ready : Crypto.Kzg.VerifyBlobKzgProofBatch.Hash.Ready l k 592
  site : Challenge.RISCV64.BlobVerifierSite img (target p (call false) base) (launch false p base s)
  data : Data l b c (launch false p base s).mem

variable {l : Layout} {p : Placement} {base : BitVec 64} {s t : CPU} {k : BitVec 64} {b : Blob} {c : Bytes48}
variable {img : Challenge.RISCV64.Image} {machine board : Machine}

theorem HashStart.invoke (h : HashStart img l p base k b c s) :
    Hash.Site img (target p (call false) base) l k b c (launch false p base s) := by
  obtain ⟨_,pos,_,args,_,header⟩ := h.start.challenge
  rw [h.stack] at args
  exact ⟨args,h.ready,h.site,pos,header.length,h.data⟩

theorem HashStart.pair (h : HashStart img l p base k b c s)
    (g : HashStart img l p base k b c t) :
    ∃ u v es, Challenge.RISCV64.BlobRun h.invoke.invoke u es ∧ Challenge.RISCV64.BlobRun g.invoke.invoke v es := by
  apply h.invoke.pair g.invoke
  exact h.start.challenge.2.2.1.trans g.start.challenge.2.2.1.symm

theorem HashStart.output (h : HashStart img l p base k b c s)
    {es} (run : Challenge.RISCV64.BlobRun h.invoke.invoke t es) :
    t.pc = link 4 (call false) base ∧
    l.row.Writes .zs s.mem t.mem ∧
    Crypto.ChaCha20.readBytes t.mem l.row.z.base 32 = Challenge.referenceBytes b c := by
  obtain ⟨_,_,lr,_,_,header⟩ := h.start.challenge
  obtain ⟨pos,_,value⟩ := h.invoke.value run
  exact ⟨pos.trans lr,header.then_writes (h.invoke.writes run),value⟩

structure EvalStart (l : Layout) (p : Placement) (base k : BitVec 64) (b : Blob) (c : Bytes48)
    (machine : Machine) (s : CPU) (m : Arm64.Memory) : Prop where
  start : Start true l p base s
  stack : s.reg 2#5 = k
  room : 800 ≤ k.toNat
  aligned : (Evaluate.RISCV64.layoutAt (launch true p base s)).low.toNat % 16 = 0
  away : (Evaluate.RISCV64.layoutAt (launch true p base s)).area.Disjoint l.row.scratch
  site : Evaluate.RISCV64.BlobEvalSite (target p (call true) base) (launch true p base s) machine
  parsed : l.row.Parsed b m 0
  hash : l.row.Writes .zs m s.mem
  bytes : Crypto.ChaCha20.readBytes s.mem l.row.z.base 32 = Challenge.referenceBytes b c

variable {m n : Arm64.Memory}

theorem EvalStart.invoke (h : EvalStart l p base k b c machine s m) :
    Evaluation.Site (target p (call true) base) l.row b c machine (launch true p base s) := by
  obtain ⟨_,pos,_,args,stk,header⟩ := h.start.evaluate
  refine ⟨h.start.valid,header.inputs h.start.valid h.parsed h.hash h.bytes,pos,args,?_,
    h.aligned,h.away,h.site⟩
  have stack : (launch true p base s).reg 2#5 = k := stk.trans h.stack
  rw [stack]
  exact h.room

open Crypto.Kzg.Evaluate.RISCV64 (BlobRun instructionBound RealizedEval sc)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)

theorem EvalStart.stack_eq (h : EvalStart l p base k b c machine s m) :
    (launch true p base s).reg 2#5 = k :=
  h.start.evaluate.2.2.2.2.1.trans h.stack

theorem EvalStart.pair (h : EvalStart l p base k b c machine s m) (g : EvalStart l p base k b c board t n)
    {parent : Crypto.Baseline.BorrowScope} {a d : Machine} {x y : CPU}
    (left right : Ambient parent) (tick : Nat)
    (ic : Included (sc (launch true p base s)) parent)
    (jc : Included (sc (launch true p base t)) parent)
    (ls : Live parent a (launch true p base s) x) (lt : Live parent d (launch true p base t) y) :
    ∃ u v es, RealizedEval h.invoke.invoke left tick a x es u ∧ RealizedEval g.invoke.invoke right tick d y es v ∧
      List.length es ≤ instructionBound h.invoke.invoke.ctx :=
  h.invoke.pair g.invoke (h.stack_eq.trans g.stack_eq.symm) left right tick ic jc ls lt

theorem EvalStart.output (h : EvalStart l p base k b c machine s m) {es} (run : BlobRun h.invoke.invoke t es) :
    t.pc = link 4 (call true) base ∧
    l.row.Writes .ys s.mem t.mem ∧
    BatchInverse.residue t.mem l.row.y.base =
      FrInverse.encodeValue (l.row.evaluation.answer (launch true p base s).mem) := by
  obtain ⟨_,_,lr,_,_,header⟩ := h.start.evaluate
  exact ⟨(h.invoke.value run).1.trans lr,header.then_writes (h.invoke.writes run),
    (h.invoke.results run).2⟩

def EvalStart.through (h : EvalStart l p base k b c machine s m) {es} (run : BlobRun h.invoke.invoke t es)
    {initial decoded : Arm64.Memory}
    (point : VerifyBlobKzgProof.PointResult c (Column.cg.cell l.row.scratch l.row.count l.row.index).base decoded 0)
    (first : Limited l.row (Column.cg.cell l.row.scratch l.row.count l.row.index) initial decoded)
    (second : Limited l.row l.row.poly decoded m) :
    ThroughEval l.row b c initial t.mem :=
  ⟨decoded,m,s.mem,(launch true p base s).mem,point,first,h.parsed,second,h.bytes,h.hash,
    h.start.evaluate.2.2.2.2.2,(h.output run).2.2,(h.output run).2.1⟩

#print axioms EvalStart.stack_eq
#print axioms EvalStart.pair
#print axioms EvalStart.output
#print axioms EvalStart.through
#print axioms HashStart.invoke
#print axioms HashStart.pair
#print axioms HashStart.output
#print axioms EvalStart.invoke
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Calculate
