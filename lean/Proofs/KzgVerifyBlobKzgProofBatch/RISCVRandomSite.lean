import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomStart
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomReturn
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVHeaderPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Transcript (work request digest Message)
open NativeHash (Log Run Resources stackArea)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open RandomArgs (Start)


def target (ctx : Context) := Dispatch.target ctx.profile (RandomArgs.call false) ctx.base
def link (ctx : Context) := Dispatch.link 4 (RandomArgs.call false) ctx.base
def entry (ctx : Context) (s : CPU) :=
  RandomArgs.launch false ctx.profile ctx.base s
def front (_ctx : Context) (s : CPU) := RandomArgs.log false s

structure Site (ctx : Context) (r : Region) (n : Nat) (batch : Batch) (s : CPU) where
  start : Start false r n ctx.profile ctx.base s
  resources : Resources (target ctx) (request batch) (entry ctx s)
  away : (stackArea (entry ctx s)).Disjoint r

variable {ctx : Context} {r : Region} {n : Nat} {a : Batch} {s t u z : CPU} {v : Input}
  {events : Log}

theorem Site.keeps (h : Site ctx r n a s) (q : Address) (_hit : r.Contains q) :
    (entry ctx s).mem.cells q = s.mem.cells q := by
  unfold entry
  rw [h.start.enter.2.2.2.2.2.2]

theorem Site.run (h : Site ctx r n a s) (msg : Message r n a)
    (encoded : EncodedByteList s.mem (work r n).base (request a)) :
    ∃ u l, Run (target ctx) (request a) (entry ctx s) u l := by
  have input : EncodedByteList (entry ctx s).mem (work r n).base (request a) :=
    encoded.preserved msg.fits msg.extent.le msg.data.valid
      (fun q hit => h.keeps q (msg.data.inside q hit))
  have ptr : (entry ctx s).reg 10 = (work r n).base :=
    h.start.enter.2.2.2.1
  rw [← ptr] at input
  exact h.resources.run msg input h.start.enter.2.1

structure Complete (h : Site ctx r v.blobs.size a s) (headLog : Events) (events : Log) (u : CPU) : Prop where
  path : PointArgs.Path ctx.profile ctx.base s headLog (entry ctx s)
  count : headLog.length = 3
  hash : Run (target ctx) (request a) (entry ctx s) u events
  pc : u.pc = link ctx
  stack : u.reg 2 = s.reg 2
  rows : Rows v r u.mem v.blobs.size a
  value : digestAt u.mem (digest r v.blobs.size).base = (Crypto.Reference.sha256 (request a)).2

theorem Site.finish (h : Site ctx r v.blobs.size a s)
    (ready : Ready r v.capacity v.blobs.size) (rows : Rows v r s.mem v.blobs.size a)
    (run : Run (target ctx) (request a) (entry ctx s) u events) :
    Complete (v := v) h (front ctx s) events u := by
  obtain ⟨path,_,ret,_,dst,sp,_⟩ := h.start.enter
  have dest : (entry ctx s).reg 11 = (digest r v.blobs.size).base := dst
  refine ⟨path,rfl,run,run.returns.pc.trans ret,?_,?_,?_⟩
  · exact run.returns.stack.trans sp
  · apply Transcript.hash_keep ready rows
    intro q hit out
    exact (run.returns.writes dest h.away q hit out).trans (h.keeps q hit)
  · rw [← dest]
    exact run.digest

#print axioms Site.keeps
#print axioms Site.run
#print axioms Site.finish
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.HashStage
