import Proofs.SHA512Update.X86UnalignedRounds

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess skipRefill)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 8192 in
theorem CallerMemory.unaligned_refill_end {base rights s message extent}
    (caller : CallerMemory base rights s message extent)
    (g : SlowRefillRounds base rights s message) :
    RefillEnd base rights s (slowExit (slowRefillStop s)) message (refillCount s + refillDirectBytes s) ∧
    SlowRoundsEffect (slowRefillStart s) (slowRefillStop s) (refillDirectCount s).toNat ∧
    SlowFinish (base - 176#64) rights s (slowRefillStop s) (refillResidual s) := by
  let r := slowRefillStart s
  let stop := slowRefillStop s
  let stage := slowExit stop
  let q := (refillDirectCount s).toNat
  let root := base - 176#64
  let start := refillCount s + refillDirectBytes s
  have rootEq : root + 176#64 = base := BitVec.sub_add_cancel base 176#64
  have len : (refillAligned (refillStart s) (refillCount s)).regs.get .r12 = refillRemaining s := g.advance.length
  have count : ((refillAligned (refillStart s) (refillCount s)).regs.get .r12).toNat / 128 = q := by
    rw [len, show q = _ from refillDirectCount_nat s]
  have modEq : ((refillAligned (refillStart s) (refillCount s)).regs.get .r12).toNat % 128 = refillResidual s := congrArg (fun v : Val => v.toNat % 128) g.advance.length
  have initial := g.site 0 (Nat.zero_le _)
  change SlowRegionSite base s r message (refillCount s + 128 * 0) at initial
  simp only [Nat.mul_zero, Nat.add_zero] at initial
  have last := g.site q (Nat.le_refl _)
  change SlowRegionSite base s stop message start at last
  have lastLength : (stop.regs.get .r12).toNat = refillResidual s := by
    have h := g.length q (Nat.le_refl _)
    change (stop.regs.get .r12).toNat = _ at h
    rw [h, show q = _ from refillDirectCount_nat s, refillResidual]
    omega
  have small : (stop.regs.get .r12).toNat < 128 := by rw [lastLength]; exact Nat.mod_lt _ (by decide)
  obtain ⟨jump, gate⟩ := caller.slow_gate_admission last.pc last.live last.text
  have stopPC : stop.rip = root + 176#64 + 231#64 := by rw [rootEq]; exact last.pc
  obtain ⟨pc, regs, mem, live⟩ := slow_gate_tail last.live stopPC small jump
  change stage.rip = _ at pc
  have text : Crypto.X86_64.FieldReplay.loaded update base stage := by
    intro i fit
    have width : Crypto.Keccak256.byteLength update = 305 := by decide +kernel
    exact (congrArg UInt8.ofBitVec ((congrArg (fun m : Mem => m.read _) mem).trans
      (last.image _ (caller_region_contains_offset _ caller.codeValid i (by change i < 2384; omega))))).trans (caller.updateCode i fit)
  have payload (i : Nat) (hi : i < q) (j : Fin 128) :
      OutsideSlow r (r.regs.get .rbp + BitVec.ofNat 64 (128 * i) + BitVec.ofNat 64 j.val) := by
    have total := refillLength_partition s
    rw [caller.payload_count] at total
    have within : refillCount s + (128 * i + j.val) < message.bytes.size := by
      change refillCount s + 128 * q + refillResidual s = message.bytes.size at total
      have := j.isLt
      omega
    apply caller.slow_descriptor_outside initial
    rw [initial.source, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      show (message.offset + refillCount s) + (128 * i + j.val) = message.offset + (refillCount s + (128 * i + j.val)) by omega]
    exact caller.descriptor_byte _ within
  have effects := slow_rounds_effect q g.rounds (caller.slow_scratch initial) payload
  have preserves (p : Val) (noBuf : ¬ (bufferRegion s).Contains p) (noFrame : ¬ (slowFrame s).Contains p)
      (noHash : ¬ (hashRegion s).Contains p) : stage.mem.read p = (described s).mem.read p := by
    change (run slowGate stop).mem.read p = _
    rw [mem]
    exact (effects.outside p (caller.slow_outside initial p noFrame noHash noBuf)).trans
      (g.advance.preserves p (fun h => noBuf (caller.refill_destination_inside h)) noFrame noHash)
  have fits : start + refillResidual s = message.bytes.size := (refillLength_partition s).trans caller.payload_count
  have site : TailSite base s stage message start (refillResidual s) := by
    apply caller.refill_tail_site (by simpa only [rootEq] using pc) live text
      (by rw [regs]; exact last.stack) (by rw [regs]; exact last.context) (by rw [regs]; exact last.source)
      ?_ (Nat.le_of_eq fits) preserves
    rw [regs, lastLength]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
  obtain ⟨place, input, restore⟩ := tail_admission caller site
  have close : SlowFinish root rights s stop (refillResidual s) := by
    refine ⟨stopPC, last.live, small, jump, ?_, ?_, input, ?_⟩
    · simpa only [rootEq] using gate
    · simpa only [rootEq] using place
    · simpa only [rootEq] using restore
  have opening : Opening (root + 176#64) rights s := by rw [rootEq]; exact caller.opening
  have branch : RepairedUpdateAccess (root + 176#64) rights (described s) skipRefill := by rw [rootEq]; exact caller.skip_refill.1
  have result := full_refill_slow_returns (refill := refillCount s) opening branch g.advance.full
    (by rw [count]; exact g.rounds)
    (caller.slow_scratch initial) (by rw [count]; exact payload)
    (by dsimp only; rw [count, modEq]; exact close)
  have outcome := result
  dsimp only at outcome
  rw [count, modEq] at outcome
  obtain ⟨path, abi, fx, _, _⟩ := outcome
  obtain ⟨_, bytes, frame⟩ := slow_exit_returns close

  change SlowRoundsEffect r stop q at fx
  exact ⟨⟨site, preserves, path, abi,
    by
      intro i
      have b := bytes i
      rw [last.context, last.source] at b
      change _ = (run slowGate stop).mem.read _
      rw [mem]
      exact b,
    by
      intro p h
      change _ = (run slowGate stop).mem.read p
      rw [mem]
      apply frame p
      rwa [last.context]⟩, fx, close⟩

end Crypto.SHA512Update.X86_64
