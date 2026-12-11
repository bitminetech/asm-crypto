import Proofs.Ed25519PointEncode.ARM64Core
import Proofs.Ed25519PointEncode.ARM64FieldValue

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Words)
open Crypto.Ed25519.Freeze.ARM64 (nthWord)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)
open Crypto.Ed25519.PublicKey (setSignBit)
open Crypto.Poly1305.ARM64 (Replay fragment_replay)

theorem storeGrants {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112) :
    EncodeFinishAccess s := by
  have sp : s.sp = (stackRegion c.cpu).base + BitVec.ofNat 64 256 := by
    rw [tail.stack]
    change c.cpu.sp - 192#64 = c.cpu.sp - 448#64 + 256#64
    bv_omega
  refine ⟨tail.stackAligned, ?_, ?_, ?_⟩
  · rw [sp]
    exact caller_region_read _ _ c.stackValid tail.stackRead 256 8 (by change 256 + 8 ≤ 448; decide)
  · intro i
    rw [sp, BitVec.add_assoc, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_read _ _ c.stackValid tail.stackRead _ _
      (by change 256 + (32 + 8 * i.val) + 8 ≤ 448; have := i.isLt; omega)
  · intro i
    rw [tail.destination]
    exact caller_region_write _ _ c.outputFits tail.outputWrite _ _
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)

set_option maxRecDepth 12000 in
theorem storeReplay {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112) :
    ∃ seen, Replay (image base) s storeResult seen (encodedPointStored s) ∧ seen.length = 6 := by
  have finish := encodeFinish_effect s (storeGrants tail)
  obtain ⟨seen, path⟩ := fragment_replay decodes.2.2.2.2.2.2.2.2.2.2.2.1 tail.pc tail.encoder
    (finish.status.trans tail.live)
  exact ⟨seen, path, by rw [path.event_count]; rfl⟩

private theorem stores_as_words (m : Arm64.Memory) (p : Word) (w : Words) :
    storeWords m p w = writeWords m p (nthWord w) 4 := by
  simp [storeWords, writeWords, nthWord]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem storeBytes {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112) :
    readWords (encodedPointStored s).mem (outputRegion c.cpu).base =
      setSignBit (encodeXLimb s) (encodeYLimb s) := by
  let value := setSignBit (encodeXLimb s) (encodeYLimb s)
  have finish := encodeFinish_effect s (storeGrants tail)
  rw [finish.memory, tail.destination, stores_as_words]
  have output (i : Fin 4) := writeWords_word s.mem (outputRegion c.cpu).base (nthWord value) 4 i.val i.isLt (by decide)
  have a : (writeWords s.mem (outputRegion c.cpu).base (nthWord value) 4).read64
      (outputRegion c.cpu).base = value.low := by simpa using output ⟨0, by decide⟩
  have b : (writeWords s.mem (outputRegion c.cpu).base (nthWord value) 4).read64
      ((outputRegion c.cpu).base + 8#64) = value.midLow := by simpa only [Fin.val_mk, Nat.reduceMul, nthWord] using output ⟨1, by decide⟩
  have cc : (writeWords s.mem (outputRegion c.cpu).base (nthWord value) 4).read64
      ((outputRegion c.cpu).base + 16#64) = value.midHigh := by simpa only [Fin.val_mk, Nat.reduceMul, nthWord] using output ⟨2, by decide⟩
  have d : (writeWords s.mem (outputRegion c.cpu).base (nthWord value) 4).read64
      ((outputRegion c.cpu).base + 24#64) = value.high := by simpa only [Fin.val_mk, Nat.reduceMul, nthWord] using output ⟨3, by decide⟩
  change readWords (writeWords s.mem (outputRegion c.cpu).base (nthWord value) 4)
    (outputRegion c.cpu).base = value
  let m := writeWords s.mem (outputRegion c.cpu).base (nthWord value) 4
  let p := (outputRegion c.cpu).base
  change (⟨m.read64 p, m.read64 (p + 8#64), m.read64 (p + 16#64), m.read64 (p + 24#64)⟩ : Words) = value
  rw [show m.read64 p = value.low from a, show m.read64 (p + 8#64) = value.midLow from b,
    show m.read64 (p + 16#64) = value.midHigh from cc, show m.read64 (p + 24#64) = value.high from d]


theorem storeFrame {base : Word} {c : Invocation base} {s : State} (tail : EncoderTail c s 112)
    (p : Word) (outside : ¬(outputRegion c.cpu).Contains p) :
    (encodedPointStored s).mem.cells p = s.mem.cells p := by
  rw [(encodeFinish_effect s (storeGrants tail)).memory, tail.destination, stores_as_words]
  apply writeWords_outside
  exact caller_outside_delta _ c.outputFits p outside

end Crypto.Ed25519.PointEncode.ARM64
