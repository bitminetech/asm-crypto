import Proofs.BlsG1Mul.ARMChosen
import Proofs.BlsG1Mul.ARMWorkspace

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64
open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)

theorem chosen_memory (s : State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (read : s.mem.canRead (scalarAddr s i) 8 = true)
    (access : ∀ j, j < 18 →
      s.mem.canRead (s.sp + 144#64 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.sp + 144#64 + offset j) 8 = true)
    (apart : SourceApart (s.sp + 144#64) (s.readReg64 .x20)) :
    (chosen s).mem = writeWords s.mem (s.sp + 144#64)
      (sourceWord s.mem (s.sp + 144#64) (s.readReg64 .x20) (scalarBit s i)) 18 := by
  let e := examined s
  let m := prepared s
  have probe : Inspected s e i := inspect_effect s i counter read
  have setup : SetupView e m := setup_effect e
  have bit : m.readReg64 .x10 = if scalarBit s i then 1#64 else 0#64 := by
    rw [setup.bit, probe.value]; rfl
  have point : m.readReg64 .x20 = s.readReg64 .x20 := setup.point.trans probe.point
  have mem : m.mem = s.mem := setup.mem.trans probe.memory
  have scratch : m.readReg64 .x14 = s.sp + 144#64 := by rw [setup.scratch, probe.stack]
  have grants : ∀ j, j < 18 →
      m.mem.canRead (m.readReg64 .x14 + offset j) 8 = true ∧
      m.mem.canRead (m.readReg64 .x20 + offset j) 8 = true ∧
      m.mem.canWrite (m.readReg64 .x14 + offset j) 8 = true := by
    intro j hj
    simpa only [mem, scratch, point] using access j hj
  have cursor : m.readReg64 .x13 = offset 0 := by simpa [offset] using setup.cursor
  have separation : SourceApart (m.readReg64 .x14) (m.readReg64 .x20) := by simpa only [scratch, point] using apart
  have permits := selectSteps_access m (scalarBit s i) bit cursor grants
  change (selectSteps m 18).mem = _
  rw [selectSteps_memory m (scalarBit s i) bit cursor 18 (by decide) permits,
    selectedMemory_words _ _ _ _ separation 18 (by decide), mem, scratch, point]

theorem chosen_frame (s : State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (read : s.mem.canRead (scalarAddr s i) 8 = true)
    (access : ∀ j, j < 18 →
      s.mem.canRead (s.sp + 144#64 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.sp + 144#64 + offset j) 8 = true)
    (apart : SourceApart (s.sp + 144#64) (s.readReg64 .x20))
    (valid : (savedRegion s).Valid) (p : BitVec 64) (outside : ¬(savedRegion s).Contains p) :
    (chosen s).mem.cells p = s.mem.cells p := by
  rw [chosen_memory s i counter read access apart]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ valid p outside)

#print axioms chosen_memory
#print axioms chosen_frame
end Crypto.BlsG1Mul.ARM64
