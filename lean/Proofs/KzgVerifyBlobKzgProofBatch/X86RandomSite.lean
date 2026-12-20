import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomStart
import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomReturn
import Proofs.KzgVerifyBlobKzgProofBatch.X86HeaderPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.HashStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Transcript (work request digest Message)
open NativeHash (Log Run Resources stackArea)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open RandomArgs (Start)
def fast (ctx : Context) : Bool := ctx.adx

def target (ctx : Context) := Dispatch.target ctx.profile (RandomArgs.call false ctx.adx) ctx.base
def link (ctx : Context) := Dispatch.link 5 (RandomArgs.call false ctx.adx) ctx.base
def entry (ctx : Context) (s : Cpu) :=
  RandomArgs.launch false ctx.adx ctx.profile ctx.base s
def front (ctx : Context) (s : Cpu) := RandomArgs.fullLog false ctx.adx ctx.profile s

structure Site (ctx : Context) (r : Region) (n : Nat) (batch : Batch) (s : Cpu) where
  start : Start false r n ctx.profile ctx.base ctx.adx ctx.auth s
  auth : Authority
  rights : auth = ctx.auth
  resources : Resources (target ctx) (request batch) auth (fast ctx) (entry ctx s)
  away : (stackArea (fast ctx) (entry ctx s)).Disjoint r

variable {ctx : Context} {r : Region} {n : Nat} {a : Batch} {s t u z : Cpu} {v : Input}
  {events : Log}

theorem Site.keeps (h : Site ctx r n a s) (q : Address) (hit : r.Contains q) :
    (byteView (entry ctx s).mem).cells q = (byteView s.mem).cells q := by
  unfold entry
  rw [h.start.enter.2.2.2.2.2.2.1,Crypto.X86_64.byteView_write64]
  exact BlsPairingCheck.outside_store _ _ h.start.safe q (fun bad => h.start.free q ⟨bad,hit⟩)

theorem Site.run (h : Site ctx r n a s) (msg : Message r n a)
    (encoded : EncodedByteList (byteView s.mem) (work r n).base (request a)) :
    ∃ u l, Run (target ctx) (request a) h.auth (fast ctx) (entry ctx s) u l := by
  have input : EncodedByteList (byteView (entry ctx s).mem) (work r n).base (request a) :=
    encoded.preserved msg.fits msg.extent.le msg.data.valid
      (fun q hit => h.keeps q (msg.data.inside q hit))
  have ptr : (entry ctx s).regs.get .rdi = (work r n).base :=
    h.start.enter.2.2.2.1
  rw [← ptr] at input
  exact h.resources.run msg input h.start.enter.2.1 h.start.enter.2.2.2.2.2.2.2

structure Complete (h : Site ctx r v.blobs.size a s) (headLog : Events) (events : Log) (u : Cpu) : Prop where
  path : Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s headLog (entry ctx s)
  count : headLog.length = 3
  hash : Run (target ctx) (request a) h.auth (fast ctx) (entry ctx s) u events
  pc : u.rip = link ctx
  stack : PointArgs.sp u = PointArgs.sp s
  rows : Rows v r (byteView u.mem) v.blobs.size a
  value : digestAt (byteView u.mem) (digest r v.blobs.size).base = (Crypto.Reference.sha256 (request a)).2

theorem Site.finish (h : Site ctx r v.blobs.size a s)
    (ready : Ready r v.capacity v.blobs.size) (rows : Rows v r (byteView s.mem) v.blobs.size a)
    (run : Run (target ctx) (request a) h.auth (fast ctx) (entry ctx s) u events) :
    Complete (v := v) h (front ctx s) events u := by
  obtain ⟨path,_,ret,_,dst,sp,_⟩ := h.start.enter
  have dest : (entry ctx s).regs.get .rsi = (digest r v.blobs.size).base := dst
  refine ⟨path,rfl,run,run.returns.pc.trans ret,?_,?_,?_⟩
  · have back : PointArgs.sp u = PointArgs.sp (entry ctx s) + 8#64 := run.returns.stack
    rw [back,entry,sp];bv_omega
  · apply Transcript.hash_keep ready rows
    intro q hit out
    exact (run.returns.writes dest h.away q hit out).trans (h.keeps q hit)
  · rw [← dest]
    exact run.digest

#print axioms Site.keeps
#print axioms Site.run
#print axioms Site.finish
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.HashStage
