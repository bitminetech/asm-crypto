import Proofs.P256PointMul.ARMChild
import Proofs.P256PointLoad.WordMemory

namespace Crypto.P256.PointMul.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_slice)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

theorem RoundRegisters.refl (s : State) : RoundRegisters s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem RoundRegisters.trans {s t u : State} (a : RoundRegisters s t) (b : RoundRegisters t u) :
    RoundRegisters s u :=
  ⟨b.stack.trans a.stack, b.output.trans a.output, b.scalar.trans a.scalar, b.counter.trans a.counter,
    b.table.trans a.table⟩

theorem Work.kept {base : BitVec 64} {s t : State} {events}
    (w : Work base s) (run : LinkedExecution (imageAt base) s events t)
    (sp : t.sp = s.sp) (live : t.status = .Running)
    (cells : ∀ p, (constants base).Contains p → t.mem.cells p = s.mem.cells p) :
    Work base t := by
  have ws : traceWorkspace t = traceWorkspace s := by simp [traceWorkspace, sp]
  have constant0 := read_limbs_on w.table.valid cells 0 (by change 0 + 32 ≤ 304; decide)
  have constant1 := read_word_on w.table.valid cells 32 (by change 32 + 8 ≤ 304; decide)
  have constant2 := read_limbs_on w.table.valid cells 272 (by change 272 + 32 ≤ 304; decide)
  refine ⟨live, ?_, ?_, ?_, ?_, ws.symm ▸ w.apart, fun r => run.keeps_code (w.loaded r), ?_, ?_, ?_⟩
  · change (t.sp &&& 15#64 == 0#64) = true
    rw [sp]
    exact w.aligned
  · rw [ws]
    exact ⟨w.readable.valid, fun p inside => Crypto.BlsFp2SignBit.ARM64.keeps_readable run p 1 (w.readable.read p inside)⟩
  · rw [ws]
    exact ⟨w.writable.valid, fun p inside =>
      (Crypto.BlsFp2SignBit.ARM64.keeps_writable run p 1).trans (w.writable.write p inside)⟩
  · exact ⟨w.table.valid, fun p inside => Crypto.BlsFp2SignBit.ARM64.keeps_readable run p 1 (w.table.read p inside)⟩
  · simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at constant0
    rw [constant0]
    exact w.primeWord
  · rw [constant1]; exact w.inverseWord
  · rw [constant2]; exact w.coefficientWord

theorem slot_base (s : State) (i : Nat) :
    (regionSlice (traceWorkspace s) (544 + i) 96).base = s.sp + BitVec.ofNat 64 i := by
  unfold regionSlice traceWorkspace stackRegion
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  have arrange : s.sp + 288#64 - 832#64 + 544#64 = s.sp := by bv_omega
  rw [arrange]

theorem Returned.outside_work {base : BitVec 64} {c : Child} {s t : State}
    (w : Work base s) (h : Returned c base s t) (p : BitVec 64)
    (away : ¬(traceWorkspace s).Contains p) : t.mem.cells p = s.mem.cells p := by
  apply h.outside
  · have low : regionSlice (traceWorkspace s) 0 544 = stackRegion s.sp 544 := by
      unfold traceWorkspace
      rw [stackRegion_slice _ _ _ _ (by decide)]
      change (⟨s.sp + 288#64 - 832#64, 544⟩ : Region) = ⟨s.sp - 544#64, 544⟩
      congr 1
      bv_omega
    rw [← low]
    exact fun hit => away (regionSlice_inside _ _ _ w.readable.valid (by change _ ≤ 832; decide) _ hit)
  · have same : regionSlice (traceWorkspace s) (544 + c.outputOffset) 96 =
        ⟨s.sp + BitVec.ofNat 64 c.outputOffset, 96⟩ :=
      congrArg (fun v => (⟨v, 96⟩ : Region)) (slot_base s c.outputOffset)
    rw [← same]
    exact fun hit => away (regionSlice_inside _ _ _ w.readable.valid
      (by change 544 + c.outputOffset + 96 ≤ 832; cases c <;> simp [Child.outputOffset]) _ hit)

theorem Returned.kept_work {base : BitVec 64} {c : Child} {s t : State} {events}
    (w : Work base s) (h : Returned c base s t) (path : LinkedExecution (imageAt base) s events t) :
    Work base t :=
  w.kept path h.registers.stack h.live (fun p hit => h.outside_work w p (fun both => w.apart p ⟨both, hit⟩))

def pointSlot (s : State) (off : Nat) : Region :=
  regionSlice (traceWorkspace s) (544 + off) 96

theorem keep_point {s t : State} {off : Nat}
    (valid : (pointSlot s off).Valid)
    (cells : ∀ q, (pointSlot s off).Contains q → t.mem.cells q = s.mem.cells q) :
    PointAdd.ARM64.readPoint t (s.sp + BitVec.ofNat 64 off) =
      PointAdd.ARM64.readPoint s (s.sp + BitVec.ofNat 64 off) := by
  have base := slot_base s off
  have eq0 := read_limbs_on valid cells 0 (by decide : 0 + 32 ≤ 96)
  have eq1 := read_limbs_on valid cells 32 (by decide : 32 + 32 ≤ 96)
  have eq2 := read_limbs_on valid cells 64 (by decide : 64 + 32 ≤ 96)
  change (pointSlot s off).base = _ at base
  rw [base, BitVec.add_zero] at eq0
  rw [base] at eq1 eq2
  unfold PointAdd.ARM64.readPoint
  rw [eq0, eq1, eq2]

private theorem nested_workspace (s : State) :
    regionSlice (traceWorkspace s) 0 544 = stackRegion s.sp 544 := by
  unfold traceWorkspace
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp + 288#64 - 832#64, 544⟩ : Region) = ⟨s.sp - 544#64, 544⟩
  congr 1
  bv_omega

theorem Returned.kept_point {base : BitVec 64} {c : Child} {s t : State} (w : Work base s)
    (h : Returned c base s t) (off : Nat) (fits : off + 96 ≤ 288)
    (apart : c.outputOffset + 96 ≤ off ∨
      off + 96 ≤ c.outputOffset) :
    PointAdd.ARM64.readPoint t (t.sp + BitVec.ofNat 64 off) =
      PointAdd.ARM64.readPoint s (s.sp + BitVec.ofNat 64 off) := by
  let written := c.outputOffset
  have slotFit : 544 + off + 96 ≤ (traceWorkspace s).bytes := by
    change _ ≤ 832
    omega
  have stackApart : (stackRegion s.sp 544).Disjoint (pointSlot s off) := by
    rw [← nested_workspace]
    exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by omega) slotFit
  have target : Region.mk (s.sp + BitVec.ofNat 64 written) 96 =
      pointSlot s written := by
    exact congrArg (fun p => (⟨p, 96⟩ : Region)) (slot_base s written).symm
  have outFit : 544 + written + 96 ≤ (traceWorkspace s).bytes := by
    change _ ≤ 832
    cases c <;> simp [written, Child.outputOffset]
  have outApart : (pointSlot s written).Disjoint (pointSlot s off) := by
    rcases apart with first | last
    · exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by change written + 96 ≤ off at first; omega) slotFit
    · intro p both
      exact regionSlices_disjoint _ _ _ _ _ w.readable.valid
        (by change off + 96 ≤ written at last; omega) outFit p ⟨both.2, both.1⟩
  rw [h.registers.stack]
  exact keep_point (regionSlice_valid _ _ _ w.readable.valid slotFit) (fun p atPoint =>
    h.outside p (fun inside => stackApart p ⟨inside, atPoint⟩)
      (fun inside => outApart p ⟨by rw [← target]; exact inside, atPoint⟩))

theorem Returned.kept_base {base : BitVec 64} {c : Child} {s t : State}
    (w : Work base s) (h : Returned c base s t) : copiedBase t = copiedBase s :=
  h.kept_point w 192 (by decide) (by cases c <;> simp [Child.outputOffset])

theorem Returned.add_kept_accumulator {base : BitVec 64} {s t : State}
    (w : Work base s) (h : Returned .add base s t) : accumulator t = accumulator s := by
  simpa only [accumulator, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    h.kept_point w 0 (by decide) (by simp [Child.outputOffset])

end Crypto.P256.PointMul.ARM64
