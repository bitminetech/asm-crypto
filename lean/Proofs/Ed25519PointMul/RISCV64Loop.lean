import Proofs.Ed25519PointMul.RISCV64Round
import Proofs.Ed25519PointMul.RISCV64Entry

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PointEncode (WellFormed fields)
open Crypto.Ed25519.PointDouble (fromBytes)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid)
open Crypto.Ed25519.PublicKey.RISCV64 (SnapshotDisjoint snapshotBase observePolyCode observePolyCode_length)
open Crypto.Poly1305.RISCV64 (reservedStack savedBase execute_keeps_register)
open Crypto.SHA512Block.RISCV64 (run_linear_pc)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
set_option maxRecDepth 16000
set_option maxHeartbeats 13000000

theorem neutralCoordinates : fromBytes neutralBytes = ⟨0, 1, 1, 0⟩ := by
  have coords : (fields neutralBytes).point = ⟨0, 1, 1, 0⟩ := by decide +kernel
  rw [PointDouble.fromBytes_fields, coords]
  simp [PointDouble.fromNat]

theorem neutralValid : WellFormed neutralBytes := by
  rw [PointDouble.formed_iff, neutralCoordinates]
  simp [PointDouble.Extended.WellFormed, PointDouble.Extended.affine, PointDouble.OnCurve]

theorem neutralAffine : (fromBytes neutralBytes).affine = (0, 1) := by
  rw [neutralCoordinates]
  simp [PointDouble.Extended.affine]

theorem frameBase {base : Addr} (c : Call base) : (frameRegion c.cpu).base = reservedStack c.start 384 := by
  unfold frameRegion slice stackRegion reservedStack
  simp only [c.startReg]
  bv_omega

theorem savedAddress {base : Addr} (c : Call base) : (savedRegion c.cpu).base = savedBase c.start := by
  unfold savedRegion slice stackRegion savedBase
  simp only [c.startReg]
  bv_omega

private theorem snapshotAway {base : Addr} (c : Call base) :
    SnapshotDisjoint (mulEntryPointers c.start) 11#5 256 := by
  intro i j
  rw [mulEntryPointers_baseReg, c.startReg, BitVec.add_assoc, ← BitVec.ofNat_add]
  have dest : snapshotBase (mulEntryPointers c.start) 256 = (snapshotRegion c.cpu).base := by
    unfold snapshotBase
    rw [mulEntryPointers_stack, ← frameBase c]
    unfold frameRegion snapshotRegion slice
    rw [BitVec.add_assoc]
    rfl
  rw [dest]
  let p := (inputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val + j.val)
  have present : (inputRegion c.cpu).Contains p := caller_region_contains_offset (inputRegion c.cpu)
    c.inputRAM.noWrap _ (by have := i.isLt; have := j.isLt; change _ < 128; omega)
  exact caller_outside_delta _ (snapshotValid c) p (fun hit => c.stackShared p
    (c.sliceContained (off := 1008) (len := 128) (by decide) (by decide) hit) (.inr (.inr (.inr present))))

structure LoopBoundary {base : Addr} (c : Call base) (s : CPU) (remaining : Nat) : Prop where
  pc : s.pc = if remaining = 0 then base + 254#64 else base + 172#64
  stack : s.reg 2#5 = (frameRegion c.cpu).base
  idx : 0 < remaining → s.reg 18#5 = BitVec.ofNat 64 (remaining - 1)
  scalar : s.reg 9#5 = (scalarRegion c.cpu).base
  dest : s.reg 8#5 = (outputRegion c.cpu).base

structure StartResult {base : Addr} (c : Call base) : Prop where
  path : Trace base c.cpu c.start (observePolyCode entryCode c.start) (pointMulEntry c.start)
  count : (observePolyCode entryCode c.start).length = 69
  cursor : LoopBoundary c (pointMulEntry c.start) 256
  snapshot : pointAt (pointMulEntry c.start) (snapshotRegion c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base
  neutral : pointAt (pointMulEntry c.start) (accumulatorRegion c.cpu).base = neutralBytes
  saved : ∀ i : Fin 13, (pointMulEntry c.start).mem.read64
    (savedBase c.start + BitVec.ofNat 64 (8 * i.val)) = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → (pointMulEntry c.start).reg r = c.cpu.reg r

theorem startReplay {base : Addr} (c : Call base) : StartResult c := by
  have away := snapshotAway c
  have source := pointMulEntry_initial c.start away
  have ready : LoopBoundary c (pointMulEntry c.start) 256 := by
    refine ⟨?_, source.stack.trans (frameBase c).symm, fun _ => source.index, source.scalar, source.destination⟩
    have h := run_linear_pc entryCode c.start (by decide +kernel)
    rw [show c.start.pc = base from c.entry] at h
    exact h
  have snapshot : pointAt (pointMulEntry c.start) (snapshotRegion c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base := by
    have addr : (pointMulEntry c.start).reg 2#5 + 256#64 = (snapshotRegion c.cpu).base := by
      rw [ready.stack]
      unfold frameRegion snapshotRegion slice
      rw [BitVec.add_assoc]
      rfl
    rw [← addr, pointMulEntry_basePoint c.start away]
    rw [mulEntryPointers_baseInput]
    · simpa only [Call.start, Call.startReg] using pointAt_view (borrow base c.cpu) c.cpu (inputRegion c.cpu).base
    · intro j
      rw [← savedAddress c, c.startReg]
      let p := (inputRegion c.cpu).base + BitVec.ofNat 64 j.val
      have valid : (savedRegion c.cpu).Valid := slice_valid c.stack.ram.noWrap (by change 1240 ≤ 1248; decide) (by decide)
      have here := caller_region_contains_offset (inputRegion c.cpu) c.inputRAM.noWrap j.val j.isLt
      have away : ¬(savedRegion c.cpu).Contains p := fun hit => c.stackShared p
        (c.sliceContained (off := 1136) (len := 104) (by decide) (by decide) hit) (.inr (.inr (.inr here)))
      exact caller_outside_delta _ valid p away
  refine ⟨entryReplay c, observePolyCode_length _ _, ready, snapshot, ?_,
    fun i => (pointMulEntry_savedWord c.start away i).trans (c.startReg _), ?_⟩
  · rw [← show (pointMulEntry c.start).reg 2#5 = (accumulatorRegion c.cpu).base from ready.stack]
    exact source.neutralPoint
  · intro r h
    rcases h with rfl | rfl
    · exact (execute_keeps_register entryCode c.start 3#5 (by decide +kernel)).trans (c.startReg _)
    · exact (execute_keeps_register entryCode c.start 4#5 (by decide +kernel)).trans (c.startReg _)

theorem roundReady {base : Addr} {c : Call base} {s : CPU} {n : Nat} (bound : n < 256)
    (h : LoopBoundary c s (n+1)) : RoundInputs c s ⟨n, bound⟩ :=
  ⟨h.pc, h.stack, h.idx (by omega), h.scalar, h.dest⟩

theorem roundFinish {base : Addr} {c : Call base} {s t : CPU} {n : Nat} (bound : n < 256)
    (h : RoundResult c s t ⟨n, bound⟩) : LoopBoundary c t n := by
  refine ⟨?_, h.stack, ?_, h.scalar, h.dest⟩
  · by_cases hn : n = 0
    · subst n; exact h.pc
    · have positive : 0 < n := by omega
      simpa [hn, positive] using h.pc
  · intro positive
    exact h.idx.trans ((show ∀ i : Fin 256, 0 < i.val →
      BitVec.ofNat 64 i.val - 1#64 = BitVec.ofNat 64 (i.val - 1) by decide +kernel) ⟨n, bound⟩ positive)

theorem loopReplay {base : Addr} (c : Call base) (remaining : Nat) (bound : remaining ≤ 256)
    {s : CPU} {prior : List (List Access)}
    (path : Trace base c.cpu c.start prior s) (cursor : LoopBoundary c s remaining)
    (snapshot : pointAt s (snapshotRegion c.cpu).base = pointAt c.cpu (inputRegion c.cpu).base)
    (refinement : Prefix (scalarAt c.start (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
      (pointAt s (accumulatorRegion c.cpu).base) c.inputValid (256 - remaining)) :
    ∃ t events, Trace base c.cpu s events t ∧ events.length ≤ 5276 * remaining ∧ LoopBoundary c t 0 ∧
      Result (scalarAt c.start (scalarRegion c.cpu).base) (pointAt c.cpu (inputRegion c.cpu).base)
        (pointAt t (accumulatorRegion c.cpu).base) c.inputValid ∧
      (∀ p, ¬(roundScratch c.cpu).Contains p → t.mem.cells p = s.mem.cells p) ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r) := by
  induction remaining generalizing s prior with
  | zero => exact ⟨s, [], .nil _, by simp, cursor, prefix_complete refinement, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ n ih =>
    let i : Fin 256 := ⟨n, by omega⟩
    have right : WellFormed (pointAt s (snapshotRegion c.cpu).base) := snapshot.symm ▸ c.inputValid
    obtain ⟨m, first, run, cost, step, doubled, added, mathD, mathA, value⟩ :=
      roundReplay c path i (roundReady i.isLt cursor) refinement.1 right
    have finish := roundFinish i.isLt step
    have copied := (roundKeepsSnapshot c step.frame).trans snapshot
    have scalar := scalarPreserved c (.nil _) path
    rw [snapshot] at mathA
    rw [scalar] at value
    have next := prefix_next (show 256 - (n+1) < 256 by omega) refinement mathD mathA
    have indexShape : 255 - (256 - (n+1)) = i.val := by dsimp [i]; omega
    have processed : 256 - (n+1) + 1 = 256 - n := by omega
    rw [indexShape, processed, ← value] at next
    obtain ⟨t, rest, tail, tailCost, returned, result, frame, kept⟩ :=
      ih (by omega) (path.append run) finish copied next
    refine ⟨t, first ++ rest, run.append tail, ?_, returned, result,
      fun p held => (frame p held).trans (step.frame p held), fun r held => (kept r held).trans (step.platform r held)⟩
    rw [List.length_append, Nat.mul_succ]
    omega

#print axioms loopReplay

end Crypto.Ed25519.PointMul.RISCV64
