import Proofs.Secp256k1PointAdd.ARMReady

namespace Crypto.Secp256k1.PointAdd.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded caller_region_read caller_outside_delta)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_word writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_word_on read_limbs_on)

set_option maxRecDepth 17000
set_option maxHeartbeats 8500000

private theorem resultOffset (i : Fin 3) : 32 * i.val + 32 ≤ 96 := by omega
private theorem outputSlotFits (i : Fin 3) : 192 + 32 * i.val + 32 ≤ 544 := by omega

theorem output_frame_from_invocation {base : BitVec 64} {s t : State} {events} (c : Invocation base s)
    (run : LinkedExecution (imageAt base) s events t)
    (sp : t.sp = (stackBuffer s).base) (out : t.readReg64 .x19 = (outputBuffer s).base) :
    OutputFrame t := by
  have target (i : Fin 3) : toCoordinate t i = regionSlice (outputBuffer s) (32 * i.val) 32 := by
    simp [toCoordinate, regionSlice, out]
  have source (i : Fin 3) : fromLocal t i = regionSlice (stackBuffer s) (192 + 32 * i.val) 32 := by
    simp [fromLocal, regionSlice, sp]
  constructor
  · intro i; rw [target]; exact regionSlice_valid _ _ _ c.output.valid (resultOffset i)
  · intro i; rw [source]; exact regionSlice_valid _ _ _ c.stackRead.valid (outputSlotFits i)
  · intro i; rw [source]; exact read_block _ _ (retains_readable run _ c.stackRead) _ (outputSlotFits i)
  · intro i; rw [target]; exact write_block _ _ (retains_writable run _ c.output) _ (resultOffset i)
  · intro i j
    rw [target, source]
    exact disjoint_subsets (fun p hit => c.stackOutput p ⟨hit.2, hit.1⟩)
      (regionSlice_inside _ _ _ c.output.valid (resultOffset i))
      (regionSlice_inside _ _ _ c.stackRead.valid (outputSlotFits j))
  · intro i j different
    rw [target, target]
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => different (Fin.ext h)) with h | h
    · exact regionSlices_disjoint _ _ _ _ _ c.output.valid (by omega) (resultOffset j)
    · intro p overlap
      exact regionSlices_disjoint _ _ _ _ _ c.output.valid (by omega) (resultOffset i) p ⟨overlap.2, overlap.1⟩

def readPoint (s : State) (ptr : BitVec 64) : Point Nat :=
  ⟨(readLimbs s.mem ptr).value, (readLimbs s.mem (ptr + 32#64)).value, (readLimbs s.mem (ptr + 64#64)).value⟩

private theorem savedBase (s : State) : (saveArea s).base = s.sp - 96#64 := by
  change s.sp - 544#64 + 448#64 = _
  bv_omega

theorem reads_saved {base : BitVec 64} {s t : State} {events} (c : Invocation base s)
    (run : LinkedExecution (imageAt base) s events t)
    (sp : t.sp = (stackBuffer s).base) :
    ∀ i : Fin 12, t.mem.canRead (t.sp + 448#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  have fits : 448 + 8 * i.val + 8 ≤ (stackBuffer s).bytes := by change _ ≤ 544; omega
  have grant := retains_readable run _ c.stackRead
  have read := caller_region_read _ _ grant.valid grant.read _ _ fits
  rw [sp, BitVec.add_assoc, show 448#64 = BitVec.ofNat 64 448 from rfl, ← BitVec.ofNat_add]
  exact read

theorem restores_saved {base : BitVec 64} {s t : State} (c : Invocation base s)
    (spl : t.sp = (stackBuffer s).base)
    (saved : ∀ p, (saveArea s).Contains p → t.mem.cells p = (frameMem s 96#64).cells p) :
    ∀ i : Fin 12, t.mem.read64 (t.sp + 448#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
  intro i
  have fits : 8 * i.val + 8 ≤ (saveArea s).bytes := by change _ ≤ 96; omega
  have valid : (saveArea s).Valid := regionSlice_valid _ _ _ c.stackRead.valid (by change 448 + 96 ≤ 544; decide)
  have same := read_word_on valid saved (8 * i.val) fits
  have pointer : t.sp + 448#64 = (saveArea s).base := by rw [spl]; rfl
  rw [pointer, same, savedBase, frameMem]
  exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

end Crypto.Secp256k1.PointAdd.ARM64
