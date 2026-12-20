import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomStart
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomReturn
import Proofs.KzgVerifyBlobKzgProofBatch.ARMHeaderPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Transcript (work request digest Message)
open NativeHash (Log Run Resources stackArea)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open RandomArgs (Start)
def fast (ctx : Context) : Bool := ctx.profile.1.contains "-sha-"

def target (ctx : Context) := Dispatch.target ctx.profile (RandomArgs.call false) ctx.base
def link (ctx : Context) := Dispatch.link 4 (RandomArgs.call false) ctx.base
def entry (ctx : Context) (s : State) :=
  RandomArgs.launch false ctx.profile ctx.base s
def front (ctx : Context) (s : State) := RandomArgs.log false ctx.profile ctx.base s

structure Site (ctx : Context) (r : Region) (n : Nat) (batch : Batch) (s : State) where
  start : Start false r n ctx.profile ctx.base s
  auth : Authority
  resources : Resources (target ctx) (request batch) auth (fast ctx) (entry ctx s)
  away : (stackArea (fast ctx) (entry ctx s)).Disjoint r

variable {ctx : Context} {r : Region} {n : Nat} {a : Batch} {s t u z : State} {v : Input}
  {events : Log}

theorem Site.keeps (h : Site ctx r n a s) (q : Address) (_hit : r.Contains q) :
    (entry ctx s).mem.cells q = s.mem.cells q := by
  unfold entry
  rw [h.start.enter.2.2.2.2.2.2.1]

theorem Site.run (h : Site ctx r n a s) (msg : Message r n a)
    (encoded : EncodedByteList s.mem (work r n).base (request a)) :
    ∃ u l, Run (target ctx) (request a) h.auth (fast ctx) (entry ctx s) u l := by
  have input : EncodedByteList (entry ctx s).mem (work r n).base (request a) :=
    encoded.preserved msg.fits msg.extent.le msg.data.valid
      (fun q hit => h.keeps q (msg.data.inside q hit))
  have ptr : (entry ctx s).readReg64 .x0 = (work r n).base :=
    h.start.enter.2.2.2.1
  rw [← ptr] at input
  exact h.resources.run msg input h.start.enter.2.1 h.start.enter.2.2.2.2.2.2.2

structure Complete (h : Site ctx r v.blobs.size a s) (headLog : Events) (events : Log) (u : State) : Prop where
  path : Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s headLog (entry ctx s)
  count : headLog.length = 3
  hash : Run (target ctx) (request a) h.auth (fast ctx) (entry ctx s) u events
  pc : u.pc = link ctx
  stack : u.sp = s.sp
  rows : Rows v r u.mem v.blobs.size a
  value : digestAt u.mem (digest r v.blobs.size).base = (Crypto.Reference.sha256 (request a)).2

theorem Site.finish (h : Site ctx r v.blobs.size a s)
    (ready : Ready r v.capacity v.blobs.size) (rows : Rows v r s.mem v.blobs.size a)
    (run : Run (target ctx) (request a) h.auth (fast ctx) (entry ctx s) u events) :
    Complete (v := v) h (front ctx s) events u := by
  obtain ⟨path,_,ret,_,dst,sp,_⟩ := h.start.enter
  have dest : (entry ctx s).readReg64 .x1 = (digest r v.blobs.size).base := dst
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.HashStage
