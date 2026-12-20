import Proofs.KzgVerifyBlobKzgProofBatch.ARMInitializePair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Records (Context Events)


structure Accesses (ctx : Context) (s : State) : Prop where
  read : Readable s
  write : Writable s
  last : s.mem.canWrite (s.sp + 64#64) 8 = true

attribute [local irreducible] cpu Entrance.cpu Entrance.opened
variable {ctx : Context} {s t u z : State} {v : Input} {e : Events}

theorem fromEntry (h : Entrance.Entry ctx v s) (r : Entrance.Run ctx v s e t true)
    (g : Accesses ctx t) : Start ctx t := by
  cases r.result with
  | accepted matched actual state pos =>
    exact ⟨⟨pos,h.profile,r.path.keeps_code h.image⟩,state.alive,g.read,g.write,g.last⟩

theorem Start.guard (h : Start ctx s) (count : (s.readReg64 .x25).toNat = v.blobs.size) :
    Loops.Guard .validate ctx.profile ctx.base 0 v.blobs.size (cpu s) := by
  have zero := congrArg BitVec.toNat h.zero
  have size := (congrArg BitVec.toNat h.count).trans count
  exact ⟨h.profile,h.pcAtLoop,zero,size,h.run.keeps_code h.image,h.liveOut⟩

def first (s : State) := cpu (Entrance.opened s)
def Route (ctx : Context) (v : Input) (s : State) (e : Events) :=
  LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s e (first s) ∧
    e.length ≤ Entrance.count .save + Entrance.Bound + 31 ∧
    Loops.Guard .validate ctx.profile ctx.base 0 v.blobs.size (first s)

theorem route (h : Entrance.Entry ctx v s) (r : Entrance.Run ctx v s e t true)
    (g : Accesses ctx t) : Route ctx v s (e ++ log t) := by
  have start := fromEntry h r g
  cases r.result with
  | accepted matched actual state pos =>
    have sz : (t.readReg64 .x25).toNat = v.blobs.size := (congrArg BitVec.toNat state.count).trans h.blobs
    have guard := start.guard (v := v) sz
    unfold Route first
    rw [← actual]
    refine ⟨r.path.append start.run,?_,guard⟩
    rw [List.length_append,length]
    exact Nat.add_le_add_right r.bound _

#print axioms fromEntry
#print axioms Start.guard
#print axioms route
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
