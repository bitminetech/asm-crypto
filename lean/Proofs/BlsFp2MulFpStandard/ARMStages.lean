import Proofs.BlsFp2MulFpStandard.ARMMiddle

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Crypto.BlsFp2MulFpStandard.ARM64

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpMul.ARM64 (frameMemory frameAddress)
open Crypto.BlsFpPow.ARM64 (read_words_of_cells)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved)

theorem ChildEffects.keeps {base : Word} {c : Call base} {hi : Bool} {s t : State} {v : Words}
    (effect : ChildEffects c hi s t v) (ready : Ready c hi s) (p : Word)
    (outLane : ¬(lane (dst c.cpu) hi).Contains p) (outChild : ¬(childFrame c.cpu).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  rw [effect.memory, writeWords, writeWords_outside _ _ _ _ _
    (caller_outside_delta _ (lane_valid rfl c.dstExtent hi) p outLane)]
  unfold frameMemory
  have pos : s.sp - 32#64 = (childFrame c.cpu).base := by
    exact congrArg Region.base (child_stack ready)
  rw [pos]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (child_valid c) p outChild)

theorem upper_ready {base : Word} (c : Call base) {s t : State} {v : Words}
    (low : Ready c false s) (effect : ChildEffects c false s t v)
    (lowMem : s.mem = savedMemory c.cpu)
    (reg19 : t.readReg64 .x19 = c.cpu.readReg64 .x0)
    (reg20 : t.readReg64 .x20 = c.cpu.readReg64 .x1)
    (reg21 : t.readReg64 .x21 = c.cpu.readReg64 .x2)
    (loaded : (scalar base).CodeLoaded (invoke true base (setUpper t)).mem)
    (perm : ∀ p, (invoke true base (setUpper t)).mem.perm p = c.cpu.mem.perm p) :
    Ready c true (invoke true base (setUpper t)) := by
  have highMem : (invoke true base (setUpper t)).mem = t.mem := rfl
  have regs := upper_regs t
  have keeps (r : Region) (apartOut : (dst c.cpu).Disjoint r)
      (apartStack : (stack c.cpu).Disjoint r) :
      SameCellsOn r.Contains (invoke true base (setUpper t)).mem c.cpu.mem := by
    intro p onRegion
    rw [highMem]
    apply Eq.trans (effect.keeps low p
      (fun h => apartOut p ⟨lane_member rfl c.dstExtent h, onRegion⟩)
      (fun h => apartStack p ⟨child_inside c h, onRegion⟩))
    rw [lowMem]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (frame_valid c) p
      (fun h => apartStack p ⟨frame_inside c h, onRegion⟩))
  have pAligned : (invoke true base (setUpper t)).spAligned = true := by
    change t.spAligned = true
    unfold State.spAligned
    rw [effect.stack]
    exact low.stack
  refine ⟨rfl, loaded, effect.live, ?_, ?_, ?_, pAligned, effect.stack.trans low.sp,
    ?_, perm, ?_, ?_, ?_, ?_, ?_⟩
  · change (invoke true base (setUpper t)).readReg64 (.gpr 0#5) = _
    rw [invoke_reg _ _ _ _ (by decide), regs.1, reg19]
    rfl
  · change (invoke true base (setUpper t)).readReg64 (.gpr 1#5) = _
    rw [invoke_reg _ _ _ _ (by decide), regs.2.1, reg20]
    rfl
  · change (invoke true base (setUpper t)).readReg64 (.gpr 2#5) = _
    rw [invoke_reg _ _ _ _ (by decide), regs.2.2, reg21]
    rfl
  · rw [invoke_link]
    exact branch_align base c.alignedCode true
  · intro p grant
    rw [highMem, effect.memory, writeWords, frameMemory]
    exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _
      (Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ (low.readPerm p grant))
  · apply read_words_of_cells _ _ _ (lane_valid rfl c.leftExtent true) (by change 48 ≤ 48; decide)
    exact fun p h => keeps (left c.cpu) c.outputLeft c.stackLeft p (lane_member rfl c.leftExtent h)
  · exact read_words_of_cells _ _ _ c.rightExtent (by change 48 ≤ 48; decide)
      (keeps (right c.cpu) c.outputRight c.stackRight)
  · exact (read_words_of_cells _ _ _ c.poolExtent (by change 48 ≤ 56; decide)
      (keeps (pool base) c.outputPool c.stackPool)).trans c.modulusMatches
  · apply Eq.trans _ c.inverseMatches
    apply read64_eq_of_cells
    intro j
    apply keeps (pool base) c.outputPool c.stackPool
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolExtent _ (by change 48 + j.val < 56; omega)

theorem last_ready {base : Word} (c : Call base) (low : Ready c false (startLow base c.cpu))
    {events : List InstructionObservation} (path : Path base c.cpu events (startHigh base c.cpu)) :
    Ready c true (startHigh base c.cpu) := by
  obtain ⟨_, effect⟩ := child_effect low
  have initial := entered_fields c.cpu
  have reg19 := ((effect.saved.regs 19 (by decide)).trans
    (invoke_reg (entered c.cpu) base false 19#5 (by decide))).trans initial.2.2.2.2.2.2.2.1
  have reg20 := ((effect.saved.regs 20 (by decide)).trans
    (invoke_reg (entered c.cpu) base false 20#5 (by decide))).trans initial.2.2.2.2.2.2.2.2.1
  have reg21 := ((effect.saved.regs 21 (by decide)).trans
    (invoke_reg (entered c.cpu) base false 21#5 (by decide))).trans initial.2.2.2.2.2.2.2.2.2
  exact upper_ready c low effect rfl reg19 reg20 reg21
    (path.keeps_code c.scalarLoaded) path.keeps_permissions

end Crypto.BlsFp2MulFpStandard.ARM64
