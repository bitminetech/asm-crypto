import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceGrants

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 2200000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Crypto.Kzg.BatchImages.RISCV64 (startCode ops reportShort)
open Records (Context Events)


open Crypto.Kzg.BatchResult (required)

attribute [local irreducible] cpu Grant
structure Entry (ctx : Context) (v : Input) (s : CPU) : Prop extends Headers ctx v s where
  access : Grant .capacity (cpu .save s)
  smallExit : v.capacity < required v.blobs.size → Grant (exitPart true) (afterCapacity (cpu .save s))
  keyAccess : required v.blobs.size ≤ v.capacity → Grant (part false) (afterCapacity (cpu .save s))
  keyExit : required v.blobs.size ≤ v.capacity → v.commitments.size ≠ v.blobs.size →
    Grant (exitPart false) (afterKeys (cpu .save s))
  proofAccess : required v.blobs.size ≤ v.capacity → v.commitments.size = v.blobs.size →
    Grant (part true) (afterKeys (cpu .save s))
  proofExit : required v.blobs.size ≤ v.capacity → v.commitments.size = v.blobs.size →
    v.proofs.size ≠ v.blobs.size → Grant (exitPart false) (afterProofs (cpu .save s))

variable {ctx : Context} {v : Input} {s t : CPU}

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

def opened (s : CPU) := afterProofs (cpu .save s)

theorem Entry.ok (h : Entry ctx v s) (ok : Matched v) :
    Preserved s (opened s) ∧ (opened s).pc = ctx.base + 72#64 := by
  have k := h.keysCheck ok.1
  have p := h.proofsCheck ok.1 ok.2.1
  exact ⟨((h.toSave.preserves.guard h.guard).compare k).compare p,advanced p ok.2.2⟩

#print axioms Entry.guard
#print axioms Entry.keysCheck
#print axioms Entry.proofsCheck
#print axioms Entry.checks
#print axioms Entry.ok
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance
