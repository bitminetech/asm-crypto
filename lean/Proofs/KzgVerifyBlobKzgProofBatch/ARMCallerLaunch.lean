import Proofs.KzgVerifyBlobKzgProofBatch.ARMCallerEntry
import Proofs.KzgVerifyBlobKzgProofBatch.CallerUnpublished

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


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : State} {v : Input} {e : Events}

structure Setup (ctx : Context) (l : Caller.Layout) (v : Input) (s : State) : Prop where
  args : Entrance.Arguments l s
  space : Caller.Space l v (frame s)
  inputs : Caller.Contents l v s.mem
  rights : Entrance.Access ctx v s
  grants : Matched v → Accesses ctx (opened s)

structure Launch (ctx : Context) (l : Caller.Layout) (v : Input) (s : State) : Prop where
  valid : (l.buffers v).Valid v
  args : Positions l v (first s)
  stack : (first s).sp = (frame s).body
  data : Caller.Contents l v (first s).mem
  writes : Caller.Unpublished l v (frame s) 96
    (Crypto.HMACSHA256.ARM64.frameMem s 96) (first s).mem
  guard : Loops.Guard .validate ctx.profile ctx.base 0 v.blobs.size (first s)

variable {l : Caller.Layout}

theorem Setup.front (h : Setup ctx l v s) : Front ctx v s :=
  ⟨h.rights.entryProof h.args h.space h.inputs,h.grants⟩

theorem Setup.public (h : Setup ctx l v s) (g : Setup ctx l v t)
    (stack : s.sp = t.sp) (link : s.readReg64 .lr = t.readReg64 .lr) : Same s t :=
  ⟨stack,h.args.cfg.trans g.args.cfg.symm,
    h.args.blobs.trans g.args.blobs.symm,
    h.args.keys.trans g.args.keys.symm,
    h.args.proofs.trans g.args.proofs.symm,
    h.args.scratch.trans g.args.scratch.symm,
    h.args.out.trans g.args.out.symm,link⟩

theorem Setup.launch (h : Setup ctx l v s) (r : Entrance.Run ctx v s e t true) :
    Launch ctx l v s := by
  have enter := h.front.entry
  obtain ⟨matchSize,access,eq⟩ := h.front.next r
  have step := fromEntry enter r access
  have args := Entrance.parameters_of_capture h.args enter eq
  have stack : t.sp = (frame s).body :=
    (congrArg Entrance.Snapshot.stack eq).trans (capturedStack s)
  have bounds := split h.space.room
  have kept := step.localWrites
  rw [stack] at kept
  cases r.result with
  | accepted _ actual state _ =>
    have data : Caller.Contents l v t.mem := by
      rw [state.mem]
      exact saveInputs h.space h.inputs
    have output : Caller.Contents l v (cpu t).mem :=
      h.space.transport data bounds.localIn (kept.outside bounds.localValid)
    have count : (t.readReg64 .x25).toNat = v.blobs.size :=
      (congrArg BitVec.toNat (congrArg Entrance.Snapshot.n eq)).trans enter.blobs
    have test := step.guard (v := v) count
    have dst : first s = cpu t := by rw [first,actual]
    refine ⟨h.space.valid.buffers matchSize.1 matchSize.2.1 matchSize.2.2,?_,?_,?_,?_,?_⟩
    · rw [dst]; exact step.positions args data
    · rw [dst]; exact step.stack.trans stack
    · rw [dst]; exact output
    · rw [dst,← state.mem]
      exact h.space.localWrite bounds (fun _ hit => hit) (kept.outside bounds.localValid)
    · rw [dst]; exact test

#print axioms Setup.front
#print axioms Setup.public
#print axioms Setup.launch
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Initialize
