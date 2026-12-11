import Proofs.SHA512Update.RISCV64SlowRounds

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.SHA512Blocks.RISCV64.Caller (tailReturned tailEnd)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase borrowedSegment_observed)
open Crypto.SHA512Update.ARM64 (readInput StateMatches)
open Crypto.Reference.SHA512Update (ethLibChain updateByteList)

def unalignedEnd (s : CPU) := slowExit (slowRounds (filledStage s) (filledCount s).toNat)

structure UnalignedTiming (base : Addr) (s : CPU) (message : Crypto.Reference.ByteList) : Prop where
  gate : SegmentAccess slowGateImage slowGate (slowRounds (filledStage s) (filledCount s).toNat) (unalignedEnd s)
  tail : TailSite base s (unalignedEnd s) message (refillCount s + filledBytes s) (filledResidual s)

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] filledStage described opened slowRounds slowExit in
theorem CallerMemory.unaligned_result_with_admission {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size)
    (unaligned : (s.reg 11#5 + BitVec.ofNat 64 (message.offset + refillCount s)) &&& 7#64 ≠ 0#64)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64) :
    UnalignedTiming base s message ∧ (
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    let stage := unalignedEnd s
    let out := tailReturned stage (filledResidual s)
    BorrowedPhase (updateScope base s extent).protected s out ∧
      ReturnResult s (tailEnd stage (filledResidual s)) out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p)) := by
  let q := (filledCount s).toNat
  let start := filledStage s
  let mid := slowRounds start q
  let phase := unalignedEnd s
  let front := c.filled_result active enough
  obtain ⟨admitted, _, path⟩ := c.slow_rounds_admission active enough unaligned q (by rfl)
  have control := slow_rounds_controls q admitted
  have result := slow_rounds_effect q admitted (c.filled_scratch active enough)
    (fun i hi j => (c.filled_payload_byte active enough i hi j).1)
  have source : mid.reg 9#5 = s.reg 11#5 + BitVec.ofNat 64 (message.offset + (refillCount s + filledBytes s)) := by
    change (slowRounds start q).reg 9#5 = _
    rw [result.source, front.source, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    rfl
  have length : (mid.reg 18#5).toNat = filledResidual s := by
    change ((slowRounds start q).reg 18#5).toNat = _
    rw [result.remaining, show q = _ from filledCount_nat s, filledResidual]
    omega
  have small : filledResidual s < 128 := Nat.mod_lt _ (by decide)
  have short : (mid.reg 18#5).toNat < 128 := length.symm ▸ small
  have pc : mid.pc = base + 222#64 :=
    control.2.2.2.2.1.trans (front.pc.trans (congrArg (base + ·) (if_neg unaligned)))
  have even : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have gate := slow_gate_at (c.updateCode.native path) pc even
  have trace := borrowedSegment_observed gate slowGate_checked.1 slowGate_checked.2 slowGate_decode
    (c.permissions.preserved path.permissions)
  have exit := slow_exit_effect pc short
  obtain ⟨retPC, mem, retSource, retCtx, retLength, retStack⟩ := exit
  have stable : FilledPreserves s phase := by
    intro p a b h d
    rw [show phase.mem = mid.mem from mem]
    exact (result.outside p (c.filled_outside active enough p a b h d)).trans
      (c.filled_preserves active enough p a b h d)
  have savedSP : phase.reg 2#5 = s.reg 2#5 - 112#64 := retStack.trans (result.stack.trans front.frame)
  have ctx : phase.reg 8#5 = s.reg 10#5 := retCtx.trans (result.context.trans front.context)
  have tail : TailSite base s phase message (refillCount s + filledBytes s) (filledResidual s) := by
    refine ⟨retPC, ctx, savedSP, retSource.trans source, ?_, (c.filled_partition active enough).le,
      small, c.filled_saved savedSP stable⟩
    rw [show phase.reg 18#5 = _ from retLength]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (127#64).toNat = 2^7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (small.trans (by decide : 128 < 2^64))]
  have toExit : BorrowedPhase (updateScope base s extent).protected s phase := by
    have eq : Crypto.Poly1305.RISCV64.execute slowGate (slowRounds (filledStage s) q) = phase := by
      unfold phase unalignedEnd slowExit q; rfl
    have whole := path.append trace
    exact ⟨_, eq ▸ whole⟩
  refine ⟨⟨(by simpa only [unalignedEnd, slowExit] using gate), tail⟩, ?_⟩
  apply c.finish_filled tail toExit stable active enough fit
  have hash : contextChain mid = (readInput mid.mem (s.reg 10#5)).chain := by
    unfold contextChain readInput
    rw [show mid.reg 8#5 = _ from result.context.trans front.context]
  have before : contextChain start = (readInput start.mem (s.reg 10#5)).chain := by
    unfold contextChain readInput
    rw [front.context]
  change (readInput phase.mem (s.reg 10#5)).chain = _
  rw [show phase.mem = mid.mem from mem, ← hash, result.chain, before,
    (c.filled_reference active enough).2.2, c.filled_blocks active enough]

theorem CallerMemory.unaligned_result {base s message extent}
    (c : CallerMemory base s message extent) (active : fill s ≠ 0#64)
    (enough : 128 ≤ (fill s).toNat + message.bytes.size)
    (unaligned : (s.reg 11#5 + BitVec.ofNat 64 (message.offset + refillCount s)) &&& 7#64 ≠ 0#64)
    (fit : (readInput s.mem (s.reg 10#5)).count.toNat + message.bytes.size < 2^64) :
    let ctx := s.reg 10#5
    let input := readInput s.mem ctx
    let stage := unalignedEnd s
    let out := tailReturned stage (filledResidual s)
    BorrowedPhase (updateScope base s extent).protected s out ∧
      ReturnResult s (tailEnd stage (filledResidual s)) out ∧
      StateMatches out.mem ctx (updateByteList input message fit).2 ∧
      (readInput out.mem ctx).chain = ethLibChain input message.bytes.data ∧
      (∀ p, ¬ (updateScope base s extent).exclusive p → out.mem.cells p = s.mem.cells p) :=
  (c.unaligned_result_with_admission active enough unaligned fit).2

end Crypto.SHA512Update.RISCV64
