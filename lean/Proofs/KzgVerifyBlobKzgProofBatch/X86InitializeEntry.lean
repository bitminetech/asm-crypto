import Proofs.KzgVerifyBlobKzgProofBatch.X86InitializePair

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk leave leave_effect record)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)
open Crypto.BlsAggregate.X86_64 (parse_test parseTested)

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)


open Dispatch (Placement)


open Records (Context Events)


structure Accesses (ctx : Context) (s : Cpu) : Prop where
  data : Ready ctx.auth s ops
  row : Loops.Counter ctx.auth s
  exitPC : canonical (ctx.base + 438#64) = true

attribute [local irreducible] cpu Entrance.cpu Entrance.opened
variable {ctx : Context} {s t u z : Cpu} {v : Input} {e : Events}

theorem fromEntry (h : Entrance.Entry ctx v s) (r : Entrance.Run ctx v s e t true)
    (g : Accesses ctx t) : Start ctx t := by
  cases r.result with
  | accepted matched actual state pos =>
    exact ⟨⟨pos,h.profile,r.path.keeps_code h.code h.image,h.code,g.data⟩,state.alive⟩

theorem Start.guard (h : Start ctx s) (g : Accesses ctx s) (count : (s.regs.get .r13).toNat = v.blobs.size) :
    Loops.Guard .validate ctx.profile ctx.base 0 v.blobs.size ctx.adx ctx.auth (cpu s) := by
  have zero := congrArg BitVec.toNat h.zero
  have size := (congrArg BitVec.toNat h.count).trans count
  refine ⟨h.profile,h.pcAtLoop,zero,size,h.run.keeps_code h.code h.image,h.code,?_,h.liveOut,?_⟩
  · unfold Loops.Counter Loops.addr
    rw [h.stack]
    exact g.row
  · rw [h.pcAtLoop,BitVec.add_assoc]
    exact g.exitPC

def first (s : Cpu) := cpu (Entrance.opened s)
def Route (ctx : Context) (v : Input) (s : Cpu) (e : Events) :=
  LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s e (first s) ∧
    e.length ≤ Entrance.count .save + Entrance.Bound + 31 ∧
    Loops.Guard .validate ctx.profile ctx.base 0 v.blobs.size ctx.adx ctx.auth (first s)

theorem route (h : Entrance.Entry ctx v s) (r : Entrance.Run ctx v s e t true)
    (g : Accesses ctx t) : Route ctx v s (e ++ log t) := by
  have start := fromEntry h r g
  cases r.result with
  | accepted matched actual state pos =>
    have sz : (t.regs.get .r13).toNat = v.blobs.size := (congrArg BitVec.toNat state.count).trans h.blobs
    have guard := start.guard g (v := v) sz
    unfold Route first
    rw [← actual]
    refine ⟨r.path.append start.run,?_,guard⟩
    rw [List.length_append,length]
    exact Nat.add_le_add_right r.bound _

#print axioms fromEntry
#print axioms Start.guard
#print axioms route
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Initialize
