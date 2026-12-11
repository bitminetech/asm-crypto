import Proofs.BlsFp12Conjugate.ARMInvocation

namespace Crypto.BlsFp12Conjugate.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_region_write caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp6Neg (fullRegion laneRegion lane_valid lane_in_full)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem Prepared.keeps_cells {s out : Arm64.State} (p : Prepared s out) (address : Word)
    (frame : (frameRegion s).Valid) (dst : (whole (targetAddr s)).Valid)
    (outsideFrame : ¬(frameRegion s).Contains address)
    (outsideLow : ¬(low (targetAddr s)).Contains address) : out.mem.cells address = s.mem.cells address := by
  rw [p.memory, copied_outside _ _ _ _ (low_valid dst) _ outsideLow, frameMem]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ frame _ outsideFrame)

theorem Prepared.keeps_read {s out : Arm64.State} (p : Prepared s out) (address : Word) (size : Nat)
    (readable : s.mem.canRead address size = true) : out.mem.canRead address size = true := by
  rw [p.memory, copyWords, frameMem]
  exact writeWords_canRead _ _ _ _ _ _ (writeWords_canRead _ _ _ _ _ _ readable)

theorem Prepared.keeps_write {s out : Arm64.State} (p : Prepared s out) (address : Word) (size : Nat) :
    out.mem.canWrite address size = s.mem.canWrite address size := by
  rw [p.memory, copyWords, frameMem, writeWords_canWrite, writeWords_canWrite]

def called (s : Arm64.State) : Arm64.State := runDecoded [call] (prepared s)

structure CalleeReady {base : Word} (c : Invocation base) : Prop where
  source : sourceAddr (called c.cpu) = highAddress (sourceAddr c.cpu)
  target : targetAddr (called c.cpu) = highAddress (targetAddr c.cpu)
  pc : (called c.cpu).pc = calleeAddr base
  link : (called c.cpu).readReg64 .lr = base + 200#64
  stack : (called c.cpu).sp = stackBase c.cpu
  memory : (called c.cpu).mem = (prepared c.cpu).mem
  boundary : Crypto.BlsFp6NegStandard.ARM64.Boundary (called c.cpu)
  words : ∀ i : Fin 6, readWords (called c.cpu).mem (laneRegion (sourceAddr (called c.cpu)) i).base =
    readWords c.cpu.mem (laneRegion (highAddress (sourceAddr c.cpu)) i).base

set_option maxRecDepth 12000 in
theorem ready_callee {base : Word} (c : Invocation base) (p : Prepared c.cpu (prepared c.cpu)) :
    CalleeReady c := by
  have atCall : (prepared c.cpu).pc = base + 196#64 := p.cursor.trans (congrArg (· + 196#64) c.pc)
  obtain ⟨calleePC, link, inArgs, outArgs, stack, mem, live⟩ := call_target base (prepared c.cpu) atCall
  have src : sourceAddr (called c.cpu) = highAddress (sourceAddr c.cpu) := inArgs.trans p.source
  have dst : targetAddr (called c.cpu) = highAddress (targetAddr c.cpu) := outArgs.trans p.target
  have table : Crypto.BlsFp6NegStandard.ARM64.table (called c.cpu) = modulusRegion base := by
    unfold Crypto.BlsFp6NegStandard.ARM64.table modulusRegion
    rw [show (called c.cpu).pc = calleeAddr base from calleePC]
  have words (i : Fin 6) : readWords (called c.cpu).mem (laneRegion (sourceAddr (called c.cpu)) i).base =
      readWords c.cpu.mem (laneRegion (highAddress (sourceAddr c.cpu)) i).base := by
    rw [src, show (called c.cpu).mem = (prepared c.cpu).mem from mem]
    apply words_agree _ _ (lane_valid _ (high_valid c.sourceValid) i)
    intro address inside
    have highInput : (high (sourceAddr c.cpu)).Contains address := lane_in_full (high_valid c.sourceValid) i inside
    apply p.keeps_cells address c.frameValid c.targetValid
    · exact fun overlap => c.frameInput address ⟨overlap, held_high c.sourceValid highInput⟩
    · exact fun overlap => low_high_separate c.sourceValid c.shares address ⟨overlap, highInput⟩
  have canon : (readFp6 c.cpu.mem (highAddress (sourceAddr c.cpu))).canonical := by
    rw [← readFp6_common]
    exact c.canonicalInput.2
  refine ⟨src, dst, calleePC, link, stack.trans p.stack, mem, ?_, words⟩
  refine ⟨live.trans (p.live.trans c.live), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (fullRegion (targetAddr (called c.cpu))).Valid
    rw [dst]
    exact high_valid c.targetValid
  · change (fullRegion (sourceAddr (called c.cpu))).Valid
    rw [src]
    exact high_valid c.sourceValid
  · change targetAddr (called c.cpu) = sourceAddr (called c.cpu) ∨
      (fullRegion (targetAddr (called c.cpu))).Disjoint (fullRegion (sourceAddr (called c.cpu)))
    rw [dst, src]
    exact high_shares c.targetValid c.sourceValid c.shares
  · rw [table]
    exact c.modulusValid
  · change (fullRegion (targetAddr (called c.cpu))).Disjoint (Crypto.BlsFp6NegStandard.ARM64.table (called c.cpu))
    rw [dst, table]
    exact fun address both => c.outputModulus address ⟨held_high c.targetValid both.1, both.2⟩
  · rw [table, show (called c.cpu).mem = (prepared c.cpu).mem from mem, ← c.modulus]
    apply words_agree _ _ c.modulusValid
    intro address inside
    apply p.keeps_cells address c.frameValid c.targetValid
    · exact fun overlap => c.frameModulus address ⟨overlap, inside⟩
    · exact fun overlap => c.outputModulus address ⟨held_low overlap, inside⟩
  · intro i
    rw [table, show (called c.cpu).mem = (prepared c.cpu).mem from mem]
    apply p.keeps_read
    rw [Nat.mul_comm]
    apply caller_region_read _ _ c.modulusValid c.readableModulus
    have := i.isLt
    change 8 * i.val + 8 ≤ 48
    omega
  · intro i j
    change (called c.cpu).mem.canRead ((laneRegion (sourceAddr (called c.cpu)) i).base +
      BitVec.ofNat 64 (j.val * 8)) 8 = true
    rw [src, show (called c.cpu).mem = (prepared c.cpu).mem from mem, Nat.mul_comm _ 8]
    apply p.keeps_read
    have valid := high_valid c.sourceValid
    apply caller_region_read _ _ (lane_valid _ valid i)
      (fun address inside => c.readableInput _ (held_high c.sourceValid (lane_in_full valid i inside)))
    have := j.isLt
    change 8 * j.val + 8 ≤ 48
    omega
  · intro i j
    change (called c.cpu).mem.canWrite ((laneRegion (targetAddr (called c.cpu)) i).base +
      BitVec.ofNat 64 (j.val * 8)) 8 = true
    rw [dst, show (called c.cpu).mem = (prepared c.cpu).mem from mem, Nat.mul_comm _ 8, p.keeps_write]
    have valid := high_valid c.targetValid
    apply caller_region_write _ _ (lane_valid _ valid i)
      (fun address inside => c.writableOutput _ (held_high c.targetValid (lane_in_full valid i inside)))
    have := j.isLt
    change 8 * j.val + 8 ≤ 48
    omega
  · intro i
    change (readWords (called c.cpu).mem (laneRegion (sourceAddr (called c.cpu)) i).base).value < _
    rw [words]
    exact canonical_lane _ _ canon i

end Crypto.BlsFp12Conjugate.ARM64
