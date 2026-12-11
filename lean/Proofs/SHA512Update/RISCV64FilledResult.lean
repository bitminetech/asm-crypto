import Proofs.SHA512Update.RISCV64BufferAdmission

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64 (execute PublicFlow)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.SHA512Blocks.RISCV64 (returned)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase forwardEven segmentFromLoadedText borrowedSegment_observed)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)
open Crypto.Reference.SHA512Update (refillSize refillBlockCount pending)
open Crypto.SHA512Update.ARM64 (readInput)

abbrev refillCore (s : CPU) := BufferSite.refill.enter (afterRefill s)
def filledStage (s : CPU) := execute alignmentGate (returned (refillCore s) 1)

structure FilledResult (base : Addr) (s : CPU) (message : Crypto.Reference.ByteList) (extent : Nat) where
  plan : FullRefill base (described s) (refillCount s)
  replay : BorrowedPhase (updateScope base s extent).protected s (filledStage s)
  pc : (filledStage s).pc = base +
    (if (s.reg 11#5 + BitVec.ofNat 64 (message.offset + refillCount s)) &&& 7#64 = 0#64
      then 138#64 else 222#64)
  context : (filledStage s).reg 8#5 = s.reg 10#5
  source : (filledStage s).reg 9#5 = s.reg 11#5 + BitVec.ofNat 64 (message.offset + refillCount s)
  remaining : ((filledStage s).reg 18#5).toNat = message.bytes.size - refillCount s
  frame : (filledStage s).reg 2#5 = s.reg 2#5 - 112#64
  total : (fill s).toNat + refillCount s = 128
  stable : ∀ p, ¬ (regionSlice (stackRegion s) 0 752).Contains p →
    ¬ (regionSlice (stackRegion s) 856 8).Contains p →
    ¬ (regionSlice (contextRegion s) 0 64).Contains p →
    ¬ (regionSlice (contextRegion s) (72 + (fill s).toNat) (refillCount s)).Contains p →
    (filledStage s).mem.cells p = (described s).mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] returned refillRouted refillCount described opened in
noncomputable def CallerMemory.filled_result {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size) :
    FilledResult base s message extent := by
  let n := refillCount s
  let stage := afterRefill s
  let resumed := returned (refillCore s) 1
  let next := filledStage s
  let front := c.refill_result active
  have entire : (fill s).toNat + n = 128 := by
    have size : n = 128 - (fill s).toNat := by
      change refillCount s = _
      rw [c.refill_counts, c.payload_count, Nat.min_eq_right (by omega)]
    have := front.oldFill
    omega
  have pc : stage.pc = base + 114#64 := by
    have small : ¬ (fill s).toNat + n < 128 := by omega
    exact front.pc.trans (congrArg (base + ·) (if_neg small))
  have entry := (described_replays (scope := updateScope base s extent) c.opening).2
  have ctx := front.effect.context.trans entry.context
  obtain ⟨_, receipt⟩ := front.replay
  have placement := c.buffer_admission .refill receipt pc ctx front.frame
  have rights := c.permissions.preserved receipt.permissions
  obtain ⟨_, compressed, _, _⟩ := BufferSite.refill.compression_matched placement.args placement.args
    placement.dispatch placement.dispatch placement.compressor placement.compressor rights rights ⟨rfl, fun _ _ => rfl⟩
  have corePath := receipt.append compressed
  have text := c.updateCode.native corePath
  have r := BufferSite.refill.resume_effect placement pc
  have retPC : resumed.pc = base + 130#64 := r.2
  have evenBase : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have split : update.take 46 ++ alignmentGateImage ++ update.drop 48 = update := by decide +kernel
  have gate : SegmentAccess alignmentGateImage alignmentGate resumed next :=
    segmentFromLoadedText base (update.take 46) alignmentGateImage (update.drop 48) alignmentGate
      retPC (retPC.symm ▸ forwardEven base 130 evenBase (by decide))
      (by rw [split]; exact text.loaded) (byteLength update + 2) text.ram text.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have after := borrowedSegment_observed gate alignmentGate_checked.1 alignmentGate_checked.2 alignmentGate_decode
    (c.permissions.preserved corePath.permissions)
  have filledWord : 128 ≤ ((described s).reg 19#5 + BitVec.ofNat 64 n).toNat := by
    rw [entry.filled, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64),
      Nat.mod_eq_of_lt (by omega : (fill s).toNat + n < 2^64), entire]
  let plan : FullRefill base (described s) n := ⟨c.refill_plan active, filledWord, placement, gate⟩
  obtain ⟨fx, routePC⟩ := full_refill_route plan
  have shift : (described s).reg 9#5 + BitVec.ofNat 64 n = s.reg 11#5 + BitVec.ofNat 64 (message.offset + n) := by
    rw [entry.source, c.payload_source, BitVec.add_assoc, ← BitVec.ofNat_add]
  have routeMem : next.mem = resumed.mem := by
    unfold next filledStage
    rw [alignment_gate_effect, Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance]
  refine ⟨plan, ⟨_, corePath.append after⟩, routePC.trans (congrArg (fun a : Addr => base +
    (if a &&& 7#64 = 0#64 then 138#64 else 222#64)) shift),
    fx.context.trans entry.context, fx.source.trans shift, ?_, fx.stack.trans entry.stack, entire, ?_⟩
  · have same : next.reg 18#5 = stage.reg 18#5 := fx.remaining.trans front.effect.remaining.symm
    rw [same]
    exact front.remaining
  · intro p noFrame noSlot noHash noDst
    rw [routeMem]
    exact (c.buffer_preserves .refill placement pc ctx front.frame p noFrame noSlot noHash).trans
      (front.stable p noDst)

end Crypto.SHA512Update.RISCV64
