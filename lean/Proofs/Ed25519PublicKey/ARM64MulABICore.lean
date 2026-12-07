import Proofs.Ed25519PublicKey.ARM64MulEntryGeometry
import Proofs.Ed25519PublicKey.ARM64MulResultGeometry
import Proofs.Ed25519PublicKey.ARM64MulOutputGrants
import Proofs.Ed25519PublicKey.ARM64MulFootprint
import Proofs.Ed25519PublicKey.ARM64AddressGeometry
import Proofs.SHA512Block.ARM64SeedFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word savedRegister read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Word)

attribute [local irreducible] mulOutput mulFinished mulPrefix mulEntered
attribute [local irreducible] mulReturned

theorem finished_asPrefix (entry : Arm64.State) : mulFinished entry = mulPrefix entry 256 := by
  unfold mulFinished
  rfl

theorem output_asCopy (entry : Arm64.State) :
    mulOutput entry = mulCopyPrefix (mulFinished entry) 4 := by
  unfold mulOutput
  exact mulOutput_shape _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem mulFinished_savedCell {base : Word} (entry : Arm64.State)
    (place : PointMulPlacement base entry)
    (frame : SnapshotFrameGrant entry)
    (baseCopy : SnapshotSequenceGrant (mulPointers entry) .x2 256)
    (neutral : MulNeutralGrant entry)
    (resources : ∀ n < 256, MulRoundResources (mulPrefix entry n))
    (j : Fin 96) :
    let addr := entry.sp - 96#64 + BitVec.ofNat 64 j.val
    (mulFinished entry).mem.cells addr = (frameMem entry 96#64).cells addr := by
  let p := entry.sp - 96#64 + BitVec.ofNat 64 j.val
  have entered := (mulEntered_geometry entry frame baseCopy neutral).1
  have position : p = (mulEntered entry).sp + BitVec.ofNat 64 (384 + j.val) := by
    unfold p
    rw [entered, show 480#64 = 96#64 + 384#64 from rfl, ← BitVec.sub_sub, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have kept := (mulPrefix_keepsAbove place resources 256 (by decide) (384 + j.val)
    (by omega) (by have := j.isLt; omega)).2
  have atFinished : (mulFinished entry).mem.cells p = (mulEntered entry).mem.cells p := by
    calc
      (mulFinished entry).mem.cells p = (mulPrefix entry 256).mem.cells p :=
        congrArg (fun state : Arm64.State => state.mem.cells p) (finished_asPrefix entry)
      _ = _ := congrArg (mulPrefix entry 256).mem.cells position
      _ = _ := kept
      _ = _ := congrArg (mulEntered entry).mem.cells position.symm
  exact atFinished.trans (mulEntered_savedCell entry frame baseCopy neutral j)

set_option maxRecDepth 8192 in
private theorem mulOutput_savedCell (start : Word) (entry : Arm64.State)
    (entrySP : entry.sp = start - 288#64)
    (dst : (mulFinished entry).readReg64 .x19 = start - 224#64)
    (access : MulOutputCopyAccess (mulFinished entry)) (j : Fin 96) :
    let addr := entry.sp - 96#64 + BitVec.ofNat 64 j.val
    (mulOutput entry).mem.cells addr = (mulFinished entry).mem.cells addr := by
  let p := entry.sp - 96#64 + BitVec.ofNat 64 j.val
  have pStack : p = start - 1504#64 + BitVec.ofNat 64 (1120 + j.val) := by
    unfold p
    rw [entrySP, BitVec.sub_sub, show 288#64 + 96#64 = 384#64 from rfl]
    have saved : start - 384#64 = start - 1504#64 + BitVec.ofNat 64 1120 := inStack start 384 1120 (by decide)
    rw [saved, BitVec.add_assoc, ← BitVec.ofNat_add]
  have apart (i : Fin 4) : 32 ≤ (p - mulDest (mulFinished entry) i.val).toNat := by
    rw [pStack, mulDest, dst, inStack start 224 1280 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add, shifted_delta]
    exact outputSeparation _ _ (by have := j.isLt; omega) (by have := i.isLt; omega)
  exact (congrArg (fun state : Arm64.State => state.mem.cells p) (output_asCopy entry)).trans
    (mulCopy_outside _ access p apart 4 (by decide))

private theorem finishOutputWords (entry : Arm64.State) (memory : Arm64.Memory)
    (bySavedRegs : ∀ j : Fin 96,
      let addr := entry.sp - 96#64 + BitVec.ofNat 64 j.val
      memory.cells addr = (frameMem entry 96#64).cells addr) :
    ∀ i : Fin 12, memory.read64 (entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        entry.readReg64 (savedRegister i.val) := by
  intro i
  have equal : memory.read64 (entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem entry 96#64).read64 (entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact bySavedRegs ⟨8 * i.val + j.val, by have := i.isLt; omega⟩
  exact equal.trans (writeWords_word _ _ _ 12 i.val i.isLt (by decide))

set_option maxRecDepth 8192 in
private theorem mulReturned_abi (s : Arm64.State)
    (aligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, (mulOutput s).mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (words : ∀ i : Fin 12, (mulOutput s).mem.read64 (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val))
    (stack : (mulOutput s).sp = s.sp - 96#64 - 384#64)
    (status : (mulOutput s).status = s.status) : SeedFrameRestored s (mulOutput s) (mulReturned s) := by
  unfold mulReturned
  obtain ⟨pc, sp, live, memory, regs⟩ :=
    Crypto.AES128CTR.ARM64.caller_restores s (mulOutput s) 384#12 aligned readable words stack status
  exact ⟨memory, sp, pc, live, regs⟩

private theorem finishOutputABI (entry : Arm64.State)
    (frame : SnapshotFrameGrant entry) (tail : MulReturnMath entry)
    (outputSP : (mulOutput entry).sp = entry.sp - 480#64)
    (words : ∀ i : Fin 12,
      (mulOutput entry).mem.read64 (entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        entry.readReg64 (savedRegister i.val))
    (live : (mulOutput entry).status = entry.status) : SeedFrameRestored entry (mulOutput entry) (mulReturned entry) := by
  have readable (slot : Fin 12) : (mulOutput entry).mem.canRead
      (entry.sp - 96#64 + BitVec.ofNat 64 (8 * slot.val)) 8 = true := by
    have savePtr : (mulOutput entry).sp + 384#64 = entry.sp - 96#64 := by
      rw [outputSP, show 480#64 = 96#64 + 384#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    rw [← savePtr]
    exact tail.readable slot
  exact mulReturned_abi entry frame.frameAligned readable words (by rw [outputSP, BitVec.sub_sub]; rfl) live

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem pointMulABI_fromCaller {base : Word} (root : Word) (entry : Arm64.State)
    (place : PointMulPlacement base entry) (entrySP : entry.sp = root - 288#64)
    (dst : entry.readReg64 .x0 = root - 224#64)
    (frame : SnapshotFrameGrant entry) (baseCopy : SnapshotSequenceGrant (mulPointers entry) .x2 256)
    (neutral : MulNeutralGrant entry) (resources : ∀ n < 256, MulRoundResources (mulPrefix entry n))
    (tail : MulReturnMath entry) :
    SeedFrameRestored entry (mulOutput entry) (mulReturned entry) := by
  let finished := mulFinished entry
  have entered := (mulEntered_geometry entry frame baseCopy neutral).1
  have finishedSP : finished.sp = entry.sp - 480#64 :=
    (congrArg Arm64.State.sp (finished_asPrefix entry)).trans
      (((mulPrefix_keepsAbove place resources 256 (by decide) 256 (by decide) (by decide)).1).trans entered)
  have outputSP : (mulOutput entry).sp = entry.sp - 480#64 :=
    (congrArg Arm64.State.sp (output_asCopy entry)).trans
      ((mulCopy_stack finished tail.output 4 (by decide)).trans finishedSP)
  have bySavedRegs (j : Fin 96) :
      let addr := entry.sp - 96#64 + BitVec.ofNat 64 j.val
      (mulOutput entry).mem.cells addr = (frameMem entry 96#64).cells addr :=
    (mulOutput_savedCell root entry entrySP (tail.destination.trans dst) tail.output j).trans
      (mulFinished_savedCell entry place frame baseCopy neutral resources j)
  have serial := pointMul_replays base entry place
  obtain ⟨events, entryTrace⟩ : LinkedPath entry (mulEntered entry) := serial.entry.linked
  have live : (mulOutput entry).status = entry.status := place.outputLive.trans entryTrace.running.symm
  exact finishOutputABI entry frame tail outputSP (finishOutputWords entry (mulOutput entry).mem bySavedRegs) live

end Crypto.Ed25519.PublicKey.ARM64
