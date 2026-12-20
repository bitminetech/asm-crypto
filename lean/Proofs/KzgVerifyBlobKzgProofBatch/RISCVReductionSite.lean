import Proofs.KzgVerifyBlobKzgProofBatch.RISCVReduction
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Transcript (Message digest randomSlot request Randomized)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.FrFromDigest (digestAt)

def target (ctx : Context) := Dispatch.target ctx.profile (RandomArgs.call true) ctx.base
def link (ctx : Context) := Dispatch.link 4 (RandomArgs.call true) ctx.base
def entry (ctx : Context) (s : CPU) :=
  RandomArgs.launch true ctx.profile ctx.base s
def front (_ctx : Context) (s : CPU) :=
  RandomArgs.log true s

structure Setup (dest : Address) (ctx : Context) (r : Region) (n : Nat) (s e : CPU) where
  start : RandomArgs.Start true r n ctx.profile ctx.base s
  call : Grant dest e
  away : (Crypto.Kzg.FrFromDigest.RISCV64.stackRegion e).Disjoint r

abbrev Site (ctx : Context) (r : Region) (n : Nat) (s : CPU) := Setup (target ctx) ctx r n s (entry ctx s)

variable {ctx : Context} {s t u z : CPU} {v : Input} {r : Region} {n : Nat}
  {a : Batch} {l k : Log}

theorem Site.keeps (h : Site ctx r n s) (p : Address) (_hit : r.Contains p) :
    (entry ctx s).mem.cells p = s.mem.cells p := by
  unfold entry
  rw [h.start.enter.2.2.2.2.2.2]

theorem Site.keeps_digest (h : Site ctx r n s) (_msg : Message r n a) :
    digestAt (entry ctx s).mem (digest r n).base = digestAt s.mem (digest r n).base := by
  unfold entry
  rw [h.start.enter.2.2.2.2.2.2]

structure Complete (v : Input) (a : Batch) (h : Site ctx r v.blobs.size s)
    (headLog : Events) (body : Log) (u : CPU) : Prop where
  path : PointArgs.Path ctx.profile ctx.base s headLog (entry ctx s)
  count : headLog.length = 4
  run : Run h.call body u
  bound : body.length ≤ Crypto.Kzg.FrFromDigest.RISCV64.stepBound
  pc : u.pc = link ctx
  stack : u.reg 2 = s.reg 2
  result : Randomized v r u.mem a

theorem Site.finish (h : Site ctx r v.blobs.size s) (msg : Message r v.blobs.size a)
    (ready : Ready r v.capacity v.blobs.size)
    (rows : Rows v r s.mem v.blobs.size a)
    (hash : digestAt s.mem (digest r v.blobs.size).base = (Crypto.Reference.sha256 (request a)).2)
    (ran : Run h.call l u) : Complete v a h (front ctx s) l u := by
  obtain ⟨path,_,ret,src,dst,sp,_⟩ := h.start.enter
  obtain ⟨pc,stack,value⟩ := ran.result
  simp only [RandomArgs.source,RandomArgs.destination,if_true] at src dst
  have inp : (entry ctx s).reg 10 = (digest r v.blobs.size).base := src
  have out : (entry ctx s).reg 11 = (randomSlot r).base := dst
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reduction
