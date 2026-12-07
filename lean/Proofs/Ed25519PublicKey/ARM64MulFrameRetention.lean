import Proofs.Ed25519PublicKey.ARM64MulABICore

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.SHA512Block.ARM64 (SeedFrameRestored)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word savedRegister read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Word)

attribute [local irreducible] mulOutput mulFinished mulPrefix mulEntered mulReturned

private theorem resultCopyAbove (cpu : Arm64.State) (sp : Word)
    (destination : cpu.readReg64 .x19 = sp + 64#64)
    (off : Nat) (low : 192 ≤ off) (high : off ≤ 544) :
    ∀ i : Fin 4, 32 ≤ (sp + BitVec.ofNat 64 off - mulDest cpu i.val).toNat := by
  intro i
  rw [mulDest, destination, BitVec.add_assoc, shifted_delta]
  have a : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
  have b : (64#64 + BitVec.ofNat 64 (32 * i.val)).toNat = 64 + 32 * i.val := by
    rw [← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [a, b]; have := i.isLt; omega)), a, b]
  have := i.isLt
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem finishedMultiply_keepsAbove {base s} (path : PointMulPlacement base s)
    (frame : SnapshotFrameGrant s) (baseCopy : SnapshotSequenceGrant (mulPointers s) .x2 256)
    (neutral : MulNeutralGrant s) (resources : ∀ n < 256, MulRoundResources (mulPrefix s n))
    (off : Nat) (high : off ≤ 544) :
    let addr := s.sp + BitVec.ofNat 64 off
    (mulFinished s).mem.cells addr = s.mem.cells addr := by
  let addr := s.sp + BitVec.ofNat 64 off
  have saved : (mulEntered s).mem.cells addr = s.mem.cells addr :=
    mulEntered_keepsAbove s frame baseCopy neutral off (by omega)
  have initSP := (mulEntered_geometry s frame baseCopy neutral).1
  have offAddr : addr = (mulEntered s).sp + BitVec.ofNat 64 (480 + off) := by
    unfold addr
    rw [initSP, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have body := (mulPrefix_keepsAbove path resources 256 (by decide) (480 + off) (by omega) (by omega)).2
  have point : (mulPrefix s 256).mem.cells addr = (mulEntered s).mem.cells addr :=
    (congrArg (mulPrefix s 256).mem.cells offAddr).trans
      (body.trans (congrArg (mulEntered s).mem.cells offAddr.symm))
  exact (congrArg (fun cpu : Arm64.State => cpu.mem.cells addr) (finished_asPrefix s)).trans (point.trans saved)

set_option maxRecDepth 8192 in
private theorem returnedMultiply_keepsAbove {s : Arm64.State} (tail : MulReturnMath s)
    (abi : SeedFrameRestored s (mulOutput s) (mulReturned s))
    (destination : s.readReg64 .x0 = s.sp + 64#64) (off : Nat) (low : 192 ≤ off) (high : off ≤ 544) :
    let addr := s.sp + BitVec.ofNat 64 off
    (mulReturned s).mem.cells addr = (mulFinished s).mem.cells addr := by
  let addr := s.sp + BitVec.ofNat 64 off
  let done := mulFinished s
  have copy := mulCopy_outside done tail.output addr
    (resultCopyAbove done s.sp (tail.destination.trans destination) off low high) 4 (by decide)
  have output : (mulOutput s).mem.cells addr = done.mem.cells addr :=
    (congrArg (fun cpu : Arm64.State => cpu.mem.cells addr) (output_asCopy s)).trans copy
  exact (congrArg (fun memory : Arm64.Memory => memory.cells addr) abi.memory).trans output

set_option maxRecDepth 8192 in
theorem pointMultiply_keepsAbove {base s} (path : PointMulPlacement base s)
    (frame : SnapshotFrameGrant s)
    (baseCopy : SnapshotSequenceGrant (mulPointers s) .x2 256)
    (neutral : MulNeutralGrant s)
    (resources : ∀ n < 256, MulRoundResources (mulPrefix s n))
    (tail : MulReturnMath s) (abi : SeedFrameRestored s (mulOutput s) (mulReturned s))
    (destination : s.readReg64 .x0 = s.sp + 64#64) (off : Nat) (low : 192 ≤ off) (high : off ≤ 544) :
    let addr := s.sp + BitVec.ofNat 64 off
    (mulReturned s).mem.cells addr = s.mem.cells addr :=
  (returnedMultiply_keepsAbove tail abi destination off low high).trans
    (finishedMultiply_keepsAbove path frame baseCopy neutral resources off high)

end Crypto.Ed25519.PublicKey.ARM64
