import Proofs.KzgVerifyBlobKzgProofBatch.ARMReduction
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Transcript (Message digest randomSlot request Randomized)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.FrFromDigest (digestAt)

def target (ctx : Context) := Dispatch.target ctx.profile (RandomArgs.call true) ctx.base
def link (ctx : Context) := Dispatch.link 4 (RandomArgs.call true) ctx.base
def entry (ctx : Context) (s : State) :=
  RandomArgs.launch true ctx.profile ctx.base s
def front (ctx : Context) (s : State) :=
  RandomArgs.log true ctx.profile ctx.base s

structure Setup (dest : Address) (ctx : Context) (r : Region) (n : Nat) (s e : State) where
  start : RandomArgs.Start true r n ctx.profile ctx.base s
  call : Grant dest e
  away : (Crypto.Kzg.FrFromDigest.ARM64.stackRegion e).Disjoint r

abbrev Site (ctx : Context) (r : Region) (n : Nat) (s : State) := Setup (target ctx) ctx r n s (entry ctx s)

variable {ctx : Context} {s t u z : State} {v : Input} {r : Region} {n : Nat}
  {a : Batch} {l k : Log}

theorem Site.keeps (h : Site ctx r n s) (p : Address) (_hit : r.Contains p) :
    (entry ctx s).mem.cells p = s.mem.cells p := by
  unfold entry
  rw [h.start.enter.2.2.2.2.2.2.1]

theorem Site.keeps_digest (h : Site ctx r n s) (_msg : Message r n a) :
    digestAt (entry ctx s).mem (digest r n).base = digestAt s.mem (digest r n).base := by
  unfold entry
  rw [h.start.enter.2.2.2.2.2.2.1]

structure Complete (v : Input) (a : Batch) (h : Site ctx r v.blobs.size s)
    (headLog : Events) (body : Log) (u : State) : Prop where
  path : Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s headLog (entry ctx s)
  count : headLog.length = 3
  run : Run h.call body u
  bound : body.length ≤ 247
  pc : u.pc = link ctx
  stack : u.sp = s.sp
  result : Randomized v r u.mem a

theorem Site.finish (h : Site ctx r v.blobs.size s) (msg : Message r v.blobs.size a)
    (ready : Ready r v.capacity v.blobs.size)
    (rows : Rows v r s.mem v.blobs.size a)
    (hash : digestAt s.mem (digest r v.blobs.size).base = (Crypto.Reference.sha256 (request a)).2)
    (ran : Run h.call l u) : Complete v a h (front ctx s) l u := by
  obtain ⟨path,_,ret,src,dst,sp,_⟩ := h.start.enter
  obtain ⟨pc,stack,value⟩ := ran.result
  simp only [RandomArgs.source,RandomArgs.destination,if_true] at src dst
  have inp : (entry ctx s).readReg64 .x0 = (digest r v.blobs.size).base := src
  have out : (entry ctx s).readReg64 .x1 = (randomSlot r).base := dst
  refine ⟨path,rfl,ran,ran.bound,pc.trans ret,?_,?_⟩
  · exact stack.trans sp
  · apply Transcript.finish ready rows msg hash
    · intro q hit away
      exact (ran.writes out h.away q hit away).trans (h.keeps q hit)
    · rw [inp,out,h.keeps_digest msg] at value
      exact value

#print axioms Site.keeps
#print axioms Site.keeps_digest
#print axioms Site.finish
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reduction
