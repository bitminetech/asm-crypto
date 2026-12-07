import Proofs.SHA512Block.ARM64SeedFrame
import Proofs.Ed25519PublicKey.ARM64CallerPowerResult

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.Reference.SHA512Block (Word)
open Crypto.X25519.Add.ARM64 (readWords storeWords)

attribute [local irreducible] powerEntered powerFinished powerCopied powerReturned

private theorem powerFinal_shape (base : Word) (s : Arm64.State) :
    powerFinished base s = powerPrefix base s 255 := by unfold powerFinished; rfl

set_option maxRecDepth 8192 in
private theorem exponentSavedCells {base s} (path : PowerPlacement base s) (frame : SnapshotFrameGrant s)
    (seed : PowerSeedAccess (powerSaved s)) (j : Fin 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
    (powerFinished base s).mem.cells p = (frameMem s 96#64).cells p := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
  have saved := powerSaved_arguments s frame
  have addr : p = (powerSaved s).sp + BitVec.ofNat 64 (64 + j.val) := by
    unfold p
    rw [saved.2.1, show 160#64 = 96#64 + 64#64 from rfl, ← BitVec.sub_sub,
      BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have initialSP : (powerEntered s).sp = (powerSaved s).sp := by
    unfold powerEntered
    exact (powerSetup_memory (powerSaved s) seed).1
  have initial : (powerEntered s).mem.cells p = (powerSaved s).mem.cells p := by
    rw [addr]
    unfold powerEntered
    exact powerSetup_keepsAbove _ seed (64 + j.val) (by omega) (by have := j.isLt; omega)
  have used : (powerPrefix base s 255).mem.cells p = (powerEntered s).mem.cells p := by
    rw [addr, ← initialSP]
    exact powerPrefix_keepsAbove path 255 (by decide) (64 + j.val) (by omega) (by have := j.isLt; omega)
  exact (congrArg (fun cpu : Arm64.State => cpu.mem.cells p) (powerFinal_shape base s)).trans
    (used.trans (initial.trans (congrArg (fun mem : Arm64.Memory => mem.cells p) saved.2.2)))

set_option maxRecDepth 8192 in
private theorem inverseCopy_savedCells {base root s} (tail : PowerReturnMath base s)
    (stack : s.sp = root - 480#64) (out : s.readReg64 .x2 = root - 480#64)
    (j : Fin 96) :
    let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
    (powerCopied base s).mem.cells p = (powerFinished base s).mem.cells p := by
  let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
  have outside : 32 ≤ (p - (powerFinished base s).readReg64 .x19).toNat := by
    unfold p
    rw [tail.destination, out, stack, BitVec.sub_sub, show 480#64 + 96#64 = 576#64 from rfl,
      inStack root 576 928 (by decide), inStack root 480 1024 (by decide), BitVec.add_assoc,
      ← BitVec.ofNat_add, shifted_delta]
    exact outputSeparation _ _ (by have := j.isLt; omega) (by decide)
  let f := powerFinished base s
  have copied : (powerCopied base s).mem = storeWords f.mem (f.readReg64 .x19) (readWords f.mem (f.sp + 32#64)) := by
    unfold powerCopied
    exact powerOutput_memory f tail.copy
  rw [copied]
  exact powerStoreWords_outside _ _ _ _ outside

private theorem readsSavedPowerWords (s : Arm64.State) (memory : Arm64.Memory)
    (kept : ∀ j : Fin 96, let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
      memory.cells p = (frameMem s 96#64).cells p) :
    ∀ i : Fin 12, memory.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
  intro i
  have equal : memory.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem s 96#64).read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kept ⟨8 * i.val + j.val, by have := i.isLt; omega⟩
  exact equal.trans (writeWords_word _ _ _ 12 i.val i.isLt (by decide))

private theorem finishPowerBodyABI (s before : Arm64.State)
    (aligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (stack : before.sp = s.sp - 96#64 - 64#64)
    (reads : ∀ i : Fin 12, before.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (words : ∀ i : Fin 12, before.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val))
    (status : before.status = s.status) : SeedFrameRestored s before (runDecoded powerRestore (powerStatusReady before)) := by
  let ready := powerStatusReady before
  have shape := powerStatus_frame before
  have loads (i : Fin 12) : ready.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    Eq.mpr (congrArg (fun m : Arm64.Memory => m.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
      shape.2.1) (reads i)
  have saved (i : Fin 12) : ready.mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) :=
    (congrArg (fun m : Arm64.Memory => m.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)))
      shape.2.1).trans (words i)
  obtain ⟨pc, sp, live, memory, regs⟩ :=
    Crypto.AES128CTR.ARM64.caller_restores s ready 64#12 aligned loads saved
      (shape.1.trans stack) (shape.2.2.1.trans status)
  unfold powerRestore
  exact ⟨memory.trans shape.2.1, sp, pc, live, regs⟩

private theorem finishPowerABI {base s} (frame : SnapshotFrameGrant s) (tail : PowerReturnMath base s)
    (stack : (powerCopied base s).sp = s.sp - 96#64 - 64#64)
    (words : ∀ i : Fin 12, (powerCopied base s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val))
    (status : (powerCopied base s).status = s.status) :
    SeedFrameRestored s (powerCopied base s) (powerReturned base s) := by
  have saveSP : (powerCopied base s).sp + 64#64 = s.sp - 96#64 :=
    (congrArg (fun p : Word => p + 64#64) stack).trans (BitVec.sub_add_cancel _ _)
  have reads (i : Fin 12) : (powerCopied base s).mem.canRead
      (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true :=
    Eq.mp (congrArg (fun p : Word => (powerCopied base s).mem.canRead
      (p + BitVec.ofNat 64 (8 * i.val)) 8 = true) saveSP) (tail.readable i)
  unfold powerReturned
  exact finishPowerBodyABI s (powerCopied base s) frame.frameAligned stack reads words status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerABI_fromCallerStack {base root s} (path : PowerPlacement base s)
    (frame : SnapshotFrameGrant s) (tail : PowerReturnMath base s)
    (avail : 1504 ≤ root.toNat) (align : root &&& 15#64 = 0#64)
    (stack : s.sp = root - 480#64)
    (inp : s.readReg64 .x0 = root - 160#64) (out : s.readReg64 .x2 = root - 480#64)
    (grants : PointStackGrants root s) :
    SeedFrameRestored s (powerCopied base s) (powerReturned base s) := by
  have seed := (powerSeed_fromCallerStack frame avail align stack inp grants).1
  have keep (j : Fin 96) : let p := s.sp - 96#64 + BitVec.ofNat 64 j.val
      (powerCopied base s).mem.cells p = (frameMem s 96#64).cells p :=
    (inverseCopy_savedCells tail stack out j).trans (exponentSavedCells path frame seed j)
  have initial := powerEntered_stack s frame
  have final := (congrArg Arm64.State.sp (powerFinal_shape base s)).trans
    ((powerPrefix_stack path 255 (by decide)).trans initial)
  have copySP : (powerCopied base s).sp = s.sp - 96#64 - 64#64 := by
    unfold powerCopied
    exact (powerOutput_stack _).trans final
  obtain ⟨events, trace⟩ := (power_replays base s path).enter.linked
  have status : (powerCopied base s).status = s.status := path.copyLive.trans trace.running.symm
  exact finishPowerABI frame tail copySP (readsSavedPowerWords s _ keep) status

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem powerCopied_keepsAbove {base s} (path : PowerPlacement base s)
    (frame : SnapshotFrameGrant s) (tail : PowerReturnMath base s)
    (seed : PowerSeedAccess (powerSaved s)) (dst : s.readReg64 .x2 = s.sp)
    (off : Nat) (above : 32 ≤ off) (limit : off ≤ 864) :
    let p := s.sp + BitVec.ofNat 64 off
    (powerCopied base s).mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 off
  let done := powerFinished base s
  have saved := powerSaved_arguments s frame
  have pos : p = (powerSaved s).sp + BitVec.ofNat 64 (160 + off) := by
    unfold p
    rw [saved.2.1, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have sameStack : (powerEntered s).sp = (powerSaved s).sp := by
    unfold powerEntered
    exact (powerSetup_memory (powerSaved s) seed).1
  have save : (powerSaved s).mem.cells p = s.mem.cells p := by
    rw [show (powerSaved s).mem = _ from saved.2.2]
    apply writeWords_outside
    have delta : p = s.sp - 96#64 + BitVec.ofNat 64 (96 + off) := by
      unfold p
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [delta, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have initial : (powerEntered s).mem.cells p = (powerSaved s).mem.cells p := by
    rw [pos]
    unfold powerEntered
    exact powerSetup_keepsAbove _ seed (160 + off) (by omega) (by omega)
  have loop : (powerPrefix base s 255).mem.cells p = (powerEntered s).mem.cells p := by
    rw [pos, ← sameStack]
    exact powerPrefix_keepsAbove path 255 (by decide) (160 + off) (by omega) (by omega)
  have apart : 32 ≤ (p - done.readReg64 .x19).toNat := by
    rw [show done.readReg64 .x19 = _ from tail.destination, dst]
    unfold p
    rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have copied : (powerCopied base s).mem = storeWords done.mem (done.readReg64 .x19)
      (readWords done.mem (done.sp + 32#64)) := by
    unfold powerCopied
    exact powerOutput_memory done tail.copy
  rw [copied]
  exact (powerStoreWords_outside _ _ _ _ apart).trans
    ((congrArg (fun cpu : Arm64.State => cpu.mem.cells p) (powerFinal_shape base s)).trans
      (loop.trans (initial.trans save)))

end Crypto.Ed25519.PublicKey.ARM64
