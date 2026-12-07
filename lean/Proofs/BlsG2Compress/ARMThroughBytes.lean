import Proofs.BlsG2Compress.ARMBytesMemory

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg (Words ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem)

def yAt (origin state : State) := readFp2 state.mem (affineY origin).base

def infinityOf (origin : State) : BitVec 64 :=
  BitVec.ofNat 64 (((readWords (captured origin).mem (origin.readReg64 .x0 + 192#64)).orReduce |||
    (readWords (captured origin).mem (origin.readReg64 .x0 + 240#64)).orReduce) == 0#64).toNat

def signOf (origin : State) : BitVec 64 :=
  BitVec.ofNat 64 (EthLib.Cryptography.Bls.Fp2.signBit
    (Crypto.BlsG2Affine.decode (point origin)).toAffine.2).toNat

structure ThroughBytes (base : Address) (origin out : State) : Prop where
  cursor : Cursor base origin out 164
  context : Context base origin out
  platform : Platform origin out
  infinity : out.readReg64 .x21 = infinityOf origin
  high : (readWords out.mem (Coefficient.high.destination origin).base).bytes.toList =
    Coefficient.high.encoding origin
  low : (readWords out.mem (Coefficient.low.destination origin).base).bytes.toList =
    Coefficient.low.encoding origin
  yCanonical : Crypto.BlsG2Neg.ValidCoordinate (yAt origin out).bytes
  sign : Crypto.BlsFp2SignBit.reference (yAt origin out).c0.bytes (yAt origin out).c1.bytes = signOf origin
  saved : ∀ p, (savedArea origin).Contains p → out.mem.cells p = (frameMem origin 96#64).cells p
  outside : ∀ p, ¬(frame origin).Contains p → ¬(output origin).Contains p → out.mem.cells p = origin.mem.cells p

private theorem saved_kept {base : Address} (c : Invocation base) {i : Coefficient} {s t : State}
    (stage : AfterBytes i base c.cpu s t) (p : Address) (saved : (savedArea c.cpu).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have apart : (bytesWork c.cpu).Disjoint (savedArea c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide : 1232 + 320 ≤ 1760)
      (by decide : 1760 + 96 ≤ 1856)
  exact stage.unchanged p (fun h => apart p ⟨h, saved⟩)
    (fun h => c.stackOutput p ⟨i.destination_inside c p h, saved_inside c p saved⟩)

private theorem join_result {base : Address} (c : Invocation base) {affine high low : State} {eHigh eLow}
    (start : PrefixResult base c.cpu affine)
    (hi : AfterBytes .high base c.cpu affine high)
    (lo : AfterBytes .low base c.cpu high low)
    (highPath : LinkedExecution (imageAt base) affine eHigh high)
    (lowPath : LinkedExecution (imageAt base) high eLow low) : ThroughBytes base c.cpu low := by
  have proof := affine_encodings start.affine
  have y : yAt c.cpu low = yAt c.cpu affine := (keeps_y c lo).trans (keeps_y c hi)
  have highResult := hi.encoding
  rw [← low_keeps_high c lo] at highResult
  refine ⟨lo.cursor, lo.context c (hi.context c start.context highPath) lowPath,
    (start.platform.trans hi.platform).trans lo.platform, lo.infinity.trans (hi.infinity.trans start.infinity),
    highResult, lo.encoding, ?_, ?_, ?_, ?_⟩
  · rw [y]
    exact proof.2.1
  · rw [y]
    exact proof.2.2.2.2
  · intro p saved
    exact (saved_kept c lo p saved).trans ((saved_kept c hi p saved).trans (start.calleeSave p saved))
  · intro p stack output
    have outside : ¬(scope base c.cpu).exclusive p := fun h => h.elim output stack
    exact (lo.outside_parent c p outside).trans ((hi.outside_parent c p outside).trans (start.outside p stack))

private theorem high_source (s : State) :
    (Coefficient.high.source s).base = (affineArea s).base + 48#64 := by
  change (affineHigh s).base = _
  rw [affine_high_eq, affine_area_eq]

set_option maxRecDepth 23000 in
set_option maxHeartbeats 9500000 in
theorem through_bytes {base : Address} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ 1049 + Crypto.BlsG2Affine.ARM64.instructionBound ∧
      LinkedExecution (imageAt base) a.cpu events outA ∧ LinkedExecution (imageAt base) b.cpu events outB ∧
      ThroughBytes base a.cpu outA ∧ ThroughBytes base b.cpu outB := by
  obtain ⟨s, t, first, limFirst, pathA, pathB, prefixA, prefixB⟩ := prefix_pair a b same
  have factsA := affine_encodings prefixA.affine
  have factsB := affine_encodings prefixB.affine
  have hiA : (readWords s.mem (Coefficient.high.source a.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [high_source]
    change (readFp2 s.mem (affineArea a.cpu).base).c1.value < _
    simpa only [Crypto.BlsFpNeg.Valid, Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] using factsA.1.2
  have hiB : (readWords t.mem (Coefficient.high.source b.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [high_source]
    change (readFp2 t.mem (affineArea b.cpu).base).c1.value < _
    simpa only [Crypto.BlsFpNeg.Valid, Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] using factsB.1.2
  obtain ⟨sh, th, highEvents, limHigh, highA, highB, midA, midB⟩ :=
    bytes_pair .high a b prefixA.affine.cursor prefixB.affine.cursor prefixA.context prefixB.context same
      hiA hiB (by rw [high_source]; exact factsA.2.2.1) (by rw [high_source]; exact factsB.2.2.1)
  have loA : (readWords sh.mem (Coefficient.low.source a.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [keeps_affine a midA .low]
    change (readFp2 s.mem (affineArea a.cpu).base).c0.value < _
    simpa only [Crypto.BlsFpNeg.Valid, Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] using factsA.1.1
  have loB : (readWords th.mem (Coefficient.low.source b.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [keeps_affine b midB .low]
    change (readFp2 t.mem (affineArea b.cpu).base).c0.value < _
    simpa only [Crypto.BlsFpNeg.Valid, Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] using factsB.1.1
  have encA : Crypto.BlsFpToBytes.reference (readWords sh.mem (Coefficient.low.source a.cpu).base).bytes =
      Coefficient.low.encoding a.cpu := by rw [keeps_affine a midA .low]; exact factsA.2.2.2.1
  have encB : Crypto.BlsFpToBytes.reference (readWords th.mem (Coefficient.low.source b.cpu).base).bytes =
      Coefficient.low.encoding b.cpu := by rw [keeps_affine b midB .low]; exact factsB.2.2.2.1
  obtain ⟨outA, outB, lowEvents, limLow, lowA, lowB, endA, endB⟩ :=
    bytes_pair .low a b midA.cursor midB.cursor (midA.context a prefixA.context highA)
      (midB.context b prefixB.context highB) same loA loB encA encB
  have common {left right : State} (child : Coefficient) (i : Cursor base a.cpu left (child.child.offset - 8))
      (j : Cursor base b.cpu right (child.child.offset - 8)) :
      invokeEvents child.child left = invokeEvents child.child right :=
    invoke_public child.child (i.pc.trans j.pc.symm) (by rw [i.stack, j.stack, same.stack])
  have highSame := common .high prefixA.affine.cursor prefixB.affine.cursor
  have lowSame := common .low midA.cursor midB.cursor
  have count (i : Coefficient) (q : State) : (invokeEvents i.child q).length = 3 := by
    simp only [invokeEvents, List.length_append, List.length_singleton, Crypto.HMACSHA256.ARM64.decodedEvents_length]
    cases i <;> rfl
  have trailB := (pathB.append highB).append lowB
  rw [← highSame, ← lowSame] at trailB
  refine ⟨outA, outB, _, ?_, (pathA.append highA).append lowA, trailB,
    join_result a prefixA midA endA highA lowA, join_result b prefixB midB endB highB lowB⟩
  simp only [List.length_append, count]
  omega

end Crypto.BlsG2Compress.ARM64
