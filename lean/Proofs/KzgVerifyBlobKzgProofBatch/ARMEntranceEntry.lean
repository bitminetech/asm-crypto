import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceGrants

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)


open Dispatch (Placement)


open Crypto.Kzg.BatchImages.ARM64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchResult (required)

structure Entry (ctx : Context) (v : Input) (s : State) : Prop extends Headers ctx v s

variable {ctx : Context} {v : Input} {s t : State}

theorem Entry.guard (h : Entry ctx v s) : Capacity ctx v (cpu .save s) :=
  h.toHeaders.guard h.toSave.preserves h.toSave.result.1

theorem Entry.keysCheck (h : Entry ctx v s) (space : required v.blobs.size ≤ v.capacity) :
    Length ctx v false (afterCapacity (cpu .save s)) := by
  have pos := h.guard.result.1
  rw [if_neg (Nat.not_lt.mpr space)] at pos
  exact h.compare (h.toSave.preserves.guard h.guard) false pos

theorem Entry.proofsCheck (h : Entry ctx v s) (space : required v.blobs.size ≤ v.capacity)
    (keys : v.commitments.size = v.blobs.size) :
    Length ctx v true (afterKeys (cpu .save s)) := by
  have c := h.keysCheck space
  have pos := c.result.1
  rw [if_pos (show observed v false = v.blobs.size from keys)] at pos
  exact h.compare ((h.toSave.preserves.guard h.guard).compare c) true pos

theorem Entry.checks (h : Entry ctx v s) : Checks ctx v (cpu .save s) := by
  have first := h.toSave.preserves.guard h.guard
  refine ⟨h.guard,?_,h.keysCheck,?_,h.proofsCheck,?_⟩
  · intro small
    have pos := h.guard.result.1
    rw [if_pos small] at pos
    exact h.exit first true pos
  · intro space bad
    have c := h.keysCheck space
    have pos := c.result.1
    rw [if_neg (show observed v false ≠ v.blobs.size from bad)] at pos
    exact h.exit (first.compare c) false pos
  · intro space keys bad
    have c := h.proofsCheck space keys
    have pos := c.result.1
    rw [if_neg (show observed v true ≠ v.blobs.size from bad)] at pos
    exact h.exit ((first.compare (h.keysCheck space)).compare c) false pos

def opened (s : State) := afterProofs (cpu .save s)

theorem Entry.ok (h : Entry ctx v s) (ok : Matched v) :
    Preserved s (opened s) ∧ (opened s).pc = ctx.base + 92#64 := by
  have k := h.keysCheck ok.1
  have p := h.proofsCheck ok.1 ok.2.1
  exact ⟨((h.toSave.preserves.guard h.guard).compare k).compare p,advanced p ok.2.2⟩

#print axioms Entry.guard
#print axioms Entry.keysCheck
#print axioms Entry.proofsCheck
#print axioms Entry.checks
#print axioms Entry.ok
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance
