import Proofs.Ed25519PublicKey.ARM64MulEntryGeometry
import Proofs.Ed25519PublicKey.ARM64PublicKeyBindings
import Proofs.Ed25519PublicKey.ARM64PublicKeyBorrowedFrame
import Proofs.Ed25519PublicKey.RISCV64BasePointImage

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (address_reconstruct caller_region_contains_offset)
open Crypto.Ed25519.PublicKey (CallerGeometry basePoint linkedBasePoint linkedBasePoint_correct)
open Crypto.Ed25519.PublicKey.RISCV64 (basePointImage)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions frameMem writeWords_outside)
open Crypto.Reference.SHA512Block (Word)

def BasePointLoaded (s : Arm64.State) (p : Word) : Prop :=
  ∀ off < 128, s.mem.read8 (p + BitVec.ofNat 64 off) = basePointImage[off]!

theorem basePointLoaded_words (s : Arm64.State) (base : Word) (loaded : BasePointLoaded s base) :
    pointAt s base = linkedBasePoint := by
  let memoryView : Crypto.RISCV64.CPU := ⟨0#64, Vector.replicate 32 0#64, s.mem⟩
  exact Crypto.Ed25519.PublicKey.RISCV64.basePointLoaded_words memoryView base loaded

private theorem armStackBase (windows : Bool) (sp : Word) :
    (stackAllocation (armProfile windows) sp).base = sp - 1504#64 := by
  cases windows <;> rfl

private theorem armBasePool {windows : Bool} {base : Word} {s : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (j : Fin 128) :
    (literalRegion (armProfile windows) base .basePoint).Contains (base + 6112#64 + BitVec.ofNat 64 j.val) := by
  have extent := geometry.literalExtent .basePoint
  cases windows <;> exact caller_region_contains_offset _ extent j.val j.isLt

private theorem armPrivateStackGap {windows : Bool} {base : Word} {s : Arm64.State}
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (j : Fin 128) (start : Word) (offset bytes : Nat) (fits : offset + bytes ≤ 1504)
    (onStack : start = (stackAllocation (armProfile windows) s.sp).base + BitVec.ofNat 64 offset) :
    bytes ≤ (base + 6112#64 + BitVec.ofNat 64 j.val - start).toNat := by
  let addr := base + 6112#64 + BitVec.ofNat 64 j.val
  let off := (addr - start).toNat
  change bytes ≤ off
  by_contra! below
  have reconstructed := address_reconstruct start addr
  change start + BitVec.ofNat 64 off = addr at reconstructed
  rw [onStack, BitVec.add_assoc, ← BitVec.ofNat_add] at reconstructed
  have within : (stackAllocation (armProfile windows) s.sp).Contains addr := by
    rw [← reconstructed]
    have height : (stackAllocation (armProfile windows) s.sp).bytes = 1504 := by cases windows <;> rfl
    exact caller_region_contains_offset _ geometry.stackValid (offset + off) (by rw [height]; omega)
  exact geometry.literalStack .basePoint addr ⟨armBasePool geometry j, within⟩

private theorem shiftedFrame (sp : Word) : sp - 288#64 - 96#64 = sp - 1504#64 + 1120#64 := by
  rw [BitVec.sub_sub, show 288#64 + 96#64 = 384#64 from rfl,
    show 1504#64 = 384#64 + 1120#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem shiftedCopy (sp : Word) : sp - 288#64 - 480#64 + 256#64 = sp - 1504#64 + 992#64 := by
  rw [BitVec.sub_sub, show 288#64 + 480#64 = 512#64 + 256#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel,
    show 1504#64 = 512#64 + 992#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]

attribute [local irreducible] publicKeyExpanded publicKeyMultiplyEntry mulPointers

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem publicKey_basePointPlacement {windows : Bool} {base : Word} {s : Arm64.State}
    (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (frame : SnapshotFrameGrant (publicKeyMultiplyEntry windows s)) (loaded : BasePointLoaded s (base + 6112#64)) :
    let ready := mulPointers (publicKeyMultiplyEntry windows s)
    SnapshotSourceSeparate ready .x2 256 ∧ (pointAt ready (ready.readReg64 .x2)).point = basePoint := by
  let entry := publicKeyMultiplyEntry windows s
  let ready := mulPointers entry
  have pointers := mulPointers_geometry entry frame
  have args := publicKeyMultiply_arguments windows s
  have callBase : entry.readReg64 .x2 = base + 6112#64 := by
    rw [show entry.readReg64 .x2 = _ from args.2.2.1, path.expandedPC, BitVec.add_assoc]
    rfl
  have src : ready.readReg64 .x2 = base + 6112#64 := pointers.2.1.trans callBase
  have expanded : (publicKeyExpanded windows s).sp = (publicKeyExpandEntry s).sp := by
    unfold publicKeyExpanded
    exact (expand_abi windows (publicKeyExpandEntry s) path.expand.tailFrame).stack
  have entrySP : entry.sp = s.sp - 288#64 := args.2.2.2.2.1.trans (expanded.trans
    ((publicKeyExpand_arguments s).2.2.2.1.trans (publicKeySaved_effect s aligned frameAligned writable).1))
  have target : ready.readReg64 .x15 = s.sp - 288#64 - 480#64 := pointers.1.trans (congrArg (· - 480#64) entrySP)
  have savedBase : entry.sp - 96#64 = (stackAllocation (armProfile windows) s.sp).base + BitVec.ofNat 64 1120 := by
    rw [entrySP, armStackBase]
    exact shiftedFrame s.sp
  have asStack (i : Fin 4) : snapshotTarget ready 256 i.val =
      (stackAllocation (armProfile windows) s.sp).base + BitVec.ofNat 64 (992 + 32 * i.val) := by
    rw [snapshotTarget, target, armStackBase]
    have addr : BitVec.ofNat 64 (256 + 32 * i.val) = 256#64 + BitVec.ofNat 64 (32 * i.val) := BitVec.ofNat_add _ _
    rw [addr, ← BitVec.add_assoc, shiftedCopy, BitVec.add_assoc, ← show BitVec.ofNat 64 992 = 992#64 from rfl,
      ← BitVec.ofNat_add]
  refine ⟨⟨?_⟩, ?_⟩
  · intro i j
    rw [src]
    exact armPrivateStackGap geometry j _ _ 32 (by have := i.isLt; omega) (asStack i)
  · obtain ⟨events, trace⟩ := (publicKey_replays windows base s path).linkedMulEntry
    have unchanged : pointAt ready (base + 6112#64) = pointAt s (base + 6112#64) := by
      apply pointAt_of_cells
      intro j
      let p := base + 6112#64 + BitVec.ofNat 64 j.val
      have outside := geometry.separates p (.inr (.inl ⟨.basePoint, armBasePool geometry j⟩))
      have saved : ready.mem.cells p = entry.mem.cells p := by
        rw [show ready.mem = _ from pointers.2.2]
        exact writeWords_outside _ _ _ 12 _ (armPrivateStackGap geometry j _ 1120 96 (by decide) savedBase)
      exact saved.trans (trace.frame_outside_exclusive scope p outside)
    rw [src, unchanged, basePointLoaded_words s _ loaded, linkedBasePoint_correct]

end Crypto.Ed25519.PublicKey.ARM64
