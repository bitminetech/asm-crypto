import Proofs.BlsFp6AddStandard.ARMResources

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFp6AddStandard.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (Word)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private theorem words_of_same_cells {m n : Arm64.Memory} (area : Region) (valid : area.Valid)
    (fits : 48 ≤ area.bytes) (same : ∀ p, area.Contains p → m.cells p = n.cells p) :
    readWords m area.base = readWords n area.base := by
  apply Crypto.BlsFp2Add.ARM64.words_from_read
  intro i
  have indexing : n.read64 (area.base + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.BlsFpNeg.ARM64.nthWord (readWords n area.base) i.val := by
    fin_cases i <;> simp [readWords, Crypto.BlsFpNeg.ARM64.nthWord]
  rw [← indexing]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset area valid _ (by have := i.isLt; have := j.isLt; omega))

theorem read_perm {m n : Arm64.Memory} {p : Word} (same : m.cells p = n.cells p) :
    m.canRead p 1 = n.canRead p 1 := by
  apply canRead_cells_eq
  intro i fit
  have : i = 0 := by omega
  simpa [this] using same

theorem child_stack {base : Word} {c : Call base} {i s} (r : Ready c i s) :
    Crypto.BlsFp2AddStandard.ARM64.frame s = lowerFrame c.cpu := by
  change Region.mk (s.sp - 48#64) 48 = Region.mk ((c.cpu.sp - 96#64) + 0#64) 48
  rw [r.sp, BitVec.add_zero]
  congr 1
  bv_omega

theorem inputs_lower {base : Word} {c : Call base} {i s} (r : Ready c i s) (hi : Bool) :
    readWords s.mem (Crypto.BlsFp2AddStandard.ARM64.lane (lane (left c.cpu) i) hi).base =
      readWords c.cpu.mem (Crypto.BlsFp2AddStandard.ARM64.lane (lane (left c.cpu) i) hi).base := by
  apply words_of_same_cells _
    (Crypto.BlsFp2AddStandard.ARM64.lane_valid rfl (lane_valid rfl c.leftExtent i) hi)
    (by change 48 ≤ 48; decide)
  intro p hp
  exact (r.inputs.cells p (.inr (.inr (.inr (.inr (.inl
    (lane_member rfl c.leftExtent
      (Crypto.BlsFp2AddStandard.ARM64.lane_member rfl (lane_valid rfl c.leftExtent i) hp)))))))).symm

theorem inputs_right {base : Word} {c : Call base} {i s} (r : Ready c i s) (hi : Bool) :
    readWords s.mem (Crypto.BlsFp2AddStandard.ARM64.lane (lane (right c.cpu) i) hi).base =
      readWords c.cpu.mem (Crypto.BlsFp2AddStandard.ARM64.lane (lane (right c.cpu) i) hi).base := by
  apply words_of_same_cells _
    (Crypto.BlsFp2AddStandard.ARM64.lane_valid rfl (lane_valid rfl c.rightExtent i) hi)
    (by change 48 ≤ 48; decide)
  intro p hp
  exact (r.inputs.cells p (.inr (.inr (.inr (.inr (.inr
    (lane_member rfl c.rightExtent
      (Crypto.BlsFp2AddStandard.ARM64.lane_member rfl (lane_valid rfl c.rightExtent i) hp)))))))).symm

def childCall {base : Word} {c : Call base} {i s} (r : Ready c i s)
    (stackRead : ∀ p, (lowerFrame c.cpu).Contains p → s.mem.canRead p 1 = true) :
    Crypto.BlsFp2AddStandard.ARM64.Call (childBase base) := by
  have la : Crypto.BlsFp2AddStandard.ARM64.left s = lane (left c.cpu) i := by
    unfold Crypto.BlsFp2AddStandard.ARM64.left
    rw [r.left]
    rfl
  have rb : Crypto.BlsFp2AddStandard.ARM64.right s = lane (right c.cpu) i := by
    unfold Crypto.BlsFp2AddStandard.ARM64.right
    rw [r.right]
    rfl
  have dstEq : Crypto.BlsFp2AddStandard.ARM64.dst s = lane (dst c.cpu) i := by
    unfold Crypto.BlsFp2AddStandard.ARM64.dst
    rw [r.dst]
    rfl
  have onLeft p (hp : (Crypto.BlsFp2AddStandard.ARM64.left s).Contains p) : (left c.cpu).Contains p :=
    lane_member rfl c.leftExtent (la ▸ hp)
  have onRight p (hp : (Crypto.BlsFp2AddStandard.ARM64.right s).Contains p) : (right c.cpu).Contains p :=
    lane_member rfl c.rightExtent (rb ▸ hp)
  have onOut p (hp : (Crypto.BlsFp2AddStandard.ARM64.dst s).Contains p) : (dst c.cpu).Contains p :=
    lane_member rfl c.dstExtent (dstEq ▸ hp)
  have onStack p (hp : (Crypto.BlsFp2AddStandard.ARM64.frame s).Contains p) : (frame c.cpu).Contains p :=
    lower_member c.stackExtent (child_stack r ▸ hp)
  refine {
    cpu := s
    pc := r.pc
    live := r.live
    wrapperLoaded := r.loaded
    scalarLoaded := r.loadedScalar
    alignedCode := child_aligned c.alignedCode
    alignedReturn := r.alignedReturn
    alignedSP := r.alignedSP
    alignedLeft := la.symm ▸ lane_aligned c.alignedLeft i
    alignedRight := rb.symm ▸ lane_aligned c.alignedRight i
    alignedOut := dstEq.symm ▸ lane_aligned c.alignedOut i
    alignedPool := c.alignedPool
    wrapperExtent := c.childExtent
    scalarExtent := c.scalarExtent
    stackExtent := (child_stack r).symm ▸ regionSlice_valid (frame c.cpu) 0 48 c.stackExtent (by change 48 ≤ 96; decide)
    stackNoWrap := ?_
    leftExtent := la.symm ▸ lane_valid rfl c.leftExtent i
    rightExtent := rb.symm ▸ lane_valid rfl c.rightExtent i
    dstExtent := dstEq.symm ▸ lane_valid rfl c.dstExtent i
    poolExtent := c.poolExtent
    outputLeft := fun p h => c.outputLeft p ⟨onOut p h.1, onLeft p h.2⟩
    outputRight := fun p h => c.outputRight p ⟨onOut p h.1, onRight p h.2⟩
    outputWrapper := fun p h => c.outputChild p ⟨onOut p h.1, h.2⟩
    outputScalar := fun p h => c.outputScalar p ⟨onOut p h.1, h.2⟩
    outputPool := fun p h => c.outputPool p ⟨onOut p h.1, h.2⟩
    stackLeft := fun p h => c.stackLeft p ⟨onStack p h.1, onLeft p h.2⟩
    stackRight := fun p h => c.stackRight p ⟨onStack p h.1, onRight p h.2⟩
    stackDst := fun p h => c.stackDst p ⟨onStack p h.1, onOut p h.2⟩
    stackWrapper := fun p h => c.stackChild p ⟨onStack p h.1, h.2⟩
    stackScalar := fun p h => c.stackScalar p ⟨onStack p h.1, h.2⟩
    stackPool := fun p h => c.stackPool p ⟨onStack p h.1, h.2⟩
    readLeft := fun p h => (read_perm (r.inputs.cells p (.inr (.inr (.inr (.inr (.inl (onLeft p h)))))))).symm.trans
      (c.readLeft p (onLeft p h))
    readRight := fun p h => (read_perm (r.inputs.cells p (.inr (.inr (.inr (.inr (.inr (onRight p h)))))))).symm.trans
      (c.readRight p (onRight p h))
    readPool := fun p h => (read_perm (r.inputs.cells p (.inr (.inr (.inr (.inl h)))))).symm.trans (c.readPool p h)
    readFrame := fun p h => stackRead p (child_stack r ▸ h)
    writeFrame := fun p h => (Crypto.BlsFp2AddStandard.ARM64.writable r.inputs.perms p).trans
      (c.writeFrame p (onStack p h))
    writeOut := fun p h => (Crypto.BlsFp2AddStandard.ARM64.writable r.inputs.perms p).trans
      (c.writeOut p (onOut p h))
    modulusMatches := ?_
    canonicalLeft := ?_
    canonicalRight := ?_
  }
  · rw [r.sp, BitVec.toNat_sub_of_le (show (48#64).toNat ≤ c.cpu.sp.toNat by
      change 48 ≤ c.cpu.sp.toNat
      have := c.stackNoWrap
      omega)]
    have := c.stackNoWrap
    change 48 ≤ c.cpu.sp.toNat - 48
    omega
  · have eq := words_of_same_cells (pool base) c.poolExtent (by change 48 ≤ 48; decide)
      (fun p hp => (r.inputs.cells p (.inr (.inr (.inr (.inl hp))))).symm)
    exact eq.trans c.modulusMatches
  · intro hi
    rw [la, inputs_lower r hi]
    exact c.canonicalLeft i hi
  · intro hi
    rw [rb, inputs_right r hi]
    exact c.canonicalRight i hi

end Crypto.BlsFp6AddStandard.ARM64
