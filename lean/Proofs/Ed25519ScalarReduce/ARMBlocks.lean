import Proofs.Ed25519ScalarReduce.ARMSnapshotGrants

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Ed25519.PublicKey.ARM64 (snapshotSrc snapshotDst snapshotOffset_normalized)
open Crypto.Poly1305.ARM64 (run_append)

def afterSnapshots (s : Arm64.State) := runDecoded (copyBlock 32) (afterLow s)

theorem setup_effect (s : Arm64.State) : runDecoded setup s = afterSnapshots s := by
  rw [setup_shape, run_append, run_append, run_append]
  rfl

theorem limbs_of_cells {m n : Arm64.Memory} (p : Addr)
    (same : ∀ i : Fin 32, m.cells (p + BitVec.ofNat 64 i.val) =
      n.cells (p + BitVec.ofNat 64 i.val)) :
    readLimbs m p = readLimbs n p := by
  have lane (k : Nat) (fits : k < 4) :
      m.read64 (p + BitVec.ofNat 64 (8 * k)) = n.read64 (p + BitVec.ofNat 64 (8 * k)) := by
    apply read64_eq_of_cells
    intro octet
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same ⟨8 * k + octet.val, by have := octet.isLt; omega⟩
  have first : m.read64 p = n.read64 p := by simpa using lane 0 (by decide)
  unfold readLimbs
  rw [first, lane 1 (by decide), lane 2 (by decide), lane 3 (by decide)]

def inputHalf (s : Arm64.State) (off : Nat) := regionSlice (inputRegion s) off 32
def stackSlot (s : Arm64.State) (off : Nat) := regionSlice (localsRegion s) off 32

theorem Invocation.input_before_copy {base : Addr} (call : Invocation base)
    (off : Nat) (fits : off + 32 ≤ 64) :
    readLimbs (beforeCopy call.cpu).mem (inputHalf call.cpu off).base =
      readLimbs call.cpu.mem (inputHalf call.cpu off).base := by
  apply limbs_of_cells
  intro i
  apply call.before_copy_shared
  intro stack
  have valid := regionSlice_valid (inputRegion call.cpu) off 32 call.input.valid fits
  have cell := caller_region_contains_offset (inputHalf call.cpu off) valid i.val i.isLt
  exact call.stackInput _ ⟨stack, regionSlice_inside _ _ _ call.input.valid fits _ cell⟩

theorem Invocation.low_copy_cursors {base : Addr} (call : Invocation base) :
    copySource (beforeCopy call.cpu) 0 = (inputHalf call.cpu 0).base ∧
      copyTarget (beforeCopy call.cpu) 0 = (stackSlot call.cpu 0).base := by
  obtain ⟨input, _, _, locals, _, _, _, _⟩ := call.before_copy_pointer
  simp only [copySource, copyTarget, snapshotSrc, snapshotDst, inputHalf, inputRegion, stackSlot, regionSlice]
  rw [input, locals, snapshotOffset_normalized 0 (by decide)]
  exact ⟨rfl, rfl⟩

theorem Invocation.low_copied {base : Addr} (call : Invocation base) :
    readLimbs (afterLow call.cpu).mem (stackSlot call.cpu 0).base =
      readLimbs call.cpu.mem (inputHalf call.cpu 0).base := by
  have copy := copied_limbs (beforeCopy call.cpu) 0 (call.first_snapshot_grants 0 (by decide))
  rw [call.low_copy_cursors.1, call.low_copy_cursors.2] at copy
  exact copy.trans (call.input_before_copy 0 (by decide))

theorem Invocation.high_copy_cursors {base : Addr} (call : Invocation base) :
    copySource (afterLow call.cpu) 32 = (inputHalf call.cpu 32).base ∧
      copyTarget (afterLow call.cpu) 32 = (stackSlot call.cpu 32).base := by
  obtain ⟨input, _, _, locals, _, _, _, _⟩ := call.before_copy_pointer
  have step := copyBlock_effect (beforeCopy call.cpu) 0 (call.first_snapshot_grants 0 (by decide))
  have afterInput : (afterLow call.cpu).readReg64 .x0 = call.cpu.readReg64 .x0 := step.input.trans input
  have afterLocals : (afterLow call.cpu).readReg64 .x15 = (localsRegion call.cpu).base :=
    step.locals.trans locals
  simp only [copySource, copyTarget, snapshotSrc, snapshotDst, inputHalf, inputRegion, stackSlot, regionSlice]
  rw [afterInput, afterLocals, snapshotOffset_normalized 32 (by decide)]
  exact ⟨rfl, rfl⟩

theorem Invocation.high_input_after_low {base : Addr} (call : Invocation base) :
    readLimbs (afterLow call.cpu).mem (inputHalf call.cpu 32).base =
      readLimbs call.cpu.mem (inputHalf call.cpu 32).base := by
  trans readLimbs (beforeCopy call.cpu).mem (inputHalf call.cpu 32).base
  · apply limbs_of_cells
    intro i
    have valid := regionSlice_valid (inputRegion call.cpu) 32 32 call.input.valid (by change 32 + 32 ≤ 64; decide)
    have source := caller_region_contains_offset (inputHalf call.cpu 32) valid i.val i.isLt
    let address := (inputHalf call.cpu 32).base + BitVec.ofNat 64 i.val
    have out : ¬ (stackSlot call.cpu 0).Contains address := by
      intro hit
      exact call.stackInput _ ⟨slot_inside call 0 32 (by decide) _ hit,
        regionSlice_inside _ _ _ call.input.valid (by change 32 + 32 ≤ 64; decide) _ source⟩
    have destValid := regionSlice_valid (localsRegion call.cpu) 0 32 call.stack.valid (by change 0 + 32 ≤ 224; decide)
    have apart := caller_outside_delta (stackSlot call.cpu 0) destValid address out
    rw [← call.low_copy_cursors.2] at apart
    exact copied_outside (beforeCopy call.cpu) 0 (call.first_snapshot_grants 0 (by decide)) address apart
  · exact call.input_before_copy 32 (by decide)

theorem Invocation.high_copied {base : Addr} (call : Invocation base) :
    readLimbs (afterSnapshots call.cpu).mem (stackSlot call.cpu 32).base =
      readLimbs call.cpu.mem (inputHalf call.cpu 32).base := by
  have copy := copied_limbs (afterLow call.cpu) 32 call.second_snapshot_grants
  rw [call.high_copy_cursors.1, call.high_copy_cursors.2] at copy
  exact copy.trans call.high_input_after_low

theorem Invocation.low_remains {base : Addr} (call : Invocation base) :
    readLimbs (afterSnapshots call.cpu).mem (stackSlot call.cpu 0).base =
      readLimbs call.cpu.mem (inputHalf call.cpu 0).base := by
  trans readLimbs (afterLow call.cpu).mem (stackSlot call.cpu 0).base
  · apply limbs_of_cells
    intro i
    have valid := regionSlice_valid (localsRegion call.cpu) 0 32 call.stack.valid (by change 0 + 32 ≤ 224; decide)
    have first := caller_region_contains_offset (stackSlot call.cpu 0) valid i.val i.isLt
    let address := (stackSlot call.cpu 0).base + BitVec.ofNat 64 i.val
    have out : ¬ (stackSlot call.cpu 32).Contains address := by
      intro other
      exact slots_separate call 0 32 (by decide) (by decide) address ⟨first, other⟩
    have destValid := regionSlice_valid (localsRegion call.cpu) 32 32 call.stack.valid (by change 32 + 32 ≤ 224; decide)
    have apart := caller_outside_delta (stackSlot call.cpu 32) destValid address out
    rw [← call.high_copy_cursors.2] at apart
    exact copied_outside (afterLow call.cpu) 32 call.second_snapshot_grants address apart
  · exact call.low_copied

end Crypto.Ed25519.ScalarReduce.ARM64
