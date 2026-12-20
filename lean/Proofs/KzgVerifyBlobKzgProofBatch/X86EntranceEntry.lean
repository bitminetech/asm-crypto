import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceGrants

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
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


open Crypto.Kzg.BatchImages.X86_64 (startCode guardOps reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchResult (required)

structure Entry (ctx : Context) (v : Input) (s : Cpu) : Prop extends Headers ctx v s where
  access : Grant ctx .capacity (cpu .save s)
  smallExit : v.capacity < required v.blobs.size → Grant ctx (exitPart true) (afterCapacity (cpu .save s))
  keyAccess : required v.blobs.size ≤ v.capacity → Grant ctx (part false) (afterCapacity (cpu .save s))
  keyExit : required v.blobs.size ≤ v.capacity → v.commitments.size ≠ v.blobs.size →
    Grant ctx (exitPart false) (afterKeys (cpu .save s))
  proofAccess : required v.blobs.size ≤ v.capacity → v.commitments.size = v.blobs.size →
    Grant ctx (part true) (afterKeys (cpu .save s))
  proofExit : required v.blobs.size ≤ v.capacity → v.commitments.size = v.blobs.size →
    v.proofs.size ≠ v.blobs.size → Grant ctx (exitPart false) (afterProofs (cpu .save s))

variable {ctx : Context} {v : Input} {s t : Cpu}

theorem Entry.guard (h : Entry ctx v s) : Capacity ctx v (cpu .save s) :=
  h.toHeaders.guard h.toSave.preserves h.toSave.result.1 h.access

theorem Entry.keysCheck (h : Entry ctx v s) (space : required v.blobs.size ≤ v.capacity) :
    Length ctx v false (afterCapacity (cpu .save s)) := by
  have pos := h.guard.result.1
  rw [if_neg (Nat.not_lt.mpr space)] at pos
  exact h.compare (h.toSave.preserves.guard h.guard) false pos (h.keyAccess space)

theorem Entry.proofsCheck (h : Entry ctx v s) (space : required v.blobs.size ≤ v.capacity)
    (keys : v.commitments.size = v.blobs.size) :
    Length ctx v true (afterKeys (cpu .save s)) := by
  have c := h.keysCheck space
  have pos := c.result.1
  rw [if_pos (show observed v false = v.blobs.size from keys)] at pos
  exact h.compare ((h.toSave.preserves.guard h.guard).compare c) true pos (h.proofAccess space keys)

theorem Entry.checks (h : Entry ctx v s) : Checks ctx v (cpu .save s) := by
  have first := h.toSave.preserves.guard h.guard
  refine ⟨h.guard,?_,h.keysCheck,?_,h.proofsCheck,?_⟩
  · intro small
    have pos := h.guard.result.1
    rw [if_pos small] at pos
    exact h.exit first true pos (h.smallExit small)
  · intro space bad
    have c := h.keysCheck space
    have pos := c.result.1
    rw [if_neg (show observed v false ≠ v.blobs.size from bad)] at pos
    exact h.exit (first.compare c) false pos (h.keyExit space bad)
  · intro space keys bad
    have c := h.proofsCheck space keys
    have pos := c.result.1
    rw [if_neg (show observed v true ≠ v.blobs.size from bad)] at pos
    exact h.exit ((first.compare (h.keysCheck space)).compare c) false pos (h.proofExit space keys bad)

def opened (s : Cpu) := afterProofs (cpu .save s)

theorem Entry.ok (h : Entry ctx v s) (ok : Matched v) :
    Preserved s (opened s) ∧ (opened s).rip = ctx.base + 69#64 := by
  have k := h.keysCheck ok.1
  have p := h.proofsCheck ok.1 ok.2.1
  exact ⟨((h.toSave.preserves.guard h.guard).compare k).compare p,advanced p ok.2.2⟩

#print axioms Entry.guard
#print axioms Entry.keysCheck
#print axioms Entry.proofsCheck
#print axioms Entry.checks
#print axioms Entry.ok
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance
