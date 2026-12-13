import Proofs.BlsG2Compress.RISCVSignReplay

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

local notation "ByteEvents" => Crypto.BlsFpToBytes.RISCV64.StandardCall.events

structure ByteRun {base : Addr} (c : Invocation base) (i : Coefficient) (before out : CPU)
    (enterEvents encodedEvents : List (List Access)) : Prop where
  enter : Replay riscvInstructions base before enterEvents (bytesEntry i before)
  count : encodedEvents.length ≤ Crypto.BlsFpToBytes.RISCV64.StandardCall.stepBound
  facts : AfterBytes i base c.cpu before out
  context : Context c out
  replay : ∃ a b d e f p q r s, encodedEvents = ByteEvents a b d e f ∧
    ∃ child : Crypto.BlsFpToBytes.RISCV64.StandardCall.Invocation (Callee.toHigh.base base),
      BytesNative child (bytesEntry i before) a b d e f p q r s out

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem bytes_pair {base : Addr} (i : Coefficient) (a b : Invocation base) (pub : SamePublic a.cpu b.cpu)
    {s t : CPU} (left : Cursor base a.cpu s (i.child.offset - i.child.argumentBytes))
    (right : Cursor base b.cpu t (i.child.offset - i.child.argumentBytes))
    (ctxA : Context a s) (ctxB : Context b t)
    (canA : (readLimbs s.mem (i.source a.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (canB : (readLimbs t.mem (i.source b.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (encA : Crypto.BlsFpToBytes.reference (readLimbs s.mem (i.source a.cpu).base).bytes = i.encoding a.cpu)
    (encB : Crypto.BlsFpToBytes.reference (readLimbs t.mem (i.source b.cpu).base).bytes = i.encoding b.cpu) :
    ∃ outA outB events, ByteRun a i s outA (observations i.child.segment s) events ∧
      ByteRun b i t outB (observations i.child.segment t) events := by
  have admissionA := bytes_entered i left canA
  have admissionB := bytes_entered i right canB
  have beforeA := bytes_call_context i left ctxA
  have beforeB := bytes_call_context i right ctxB
  obtain ⟨a₀, a₁, a₂, a₃, a₄, p, q, r, s', outA, replayA⟩ :=
    bytes_native (bytesChild i left ctxA canA) (toBytesInvocation_cpu admissionA beforeA)
  obtain ⟨b₀, b₁, b₂, b₃, b₄, p', q', r', t', outB, replayB⟩ :=
    bytes_native (bytesChild i right ctxB canB) (toBytesInvocation_cpu admissionB beforeB)
  have equality := Crypto.BlsFpToBytes.RISCV64.StandardCall.public_trace (bytes_public i pub left right ctxA ctxB canA canB)
    replayA.original replayB.original
  have bound : (ByteEvents a₀ a₁ a₂ a₃ a₄).length ≤ Crypto.BlsFpToBytes.RISCV64.StandardCall.stepBound := by
    simp only [Crypto.BlsFpToBytes.RISCV64.StandardCall.events, List.length_append, replayA.start.event_count,
      replayA.before.event_count, replayA.product.event_count, replayA.after.event_count, replayA.finish.event_count,
      Crypto.BlsFpToBytes.RISCV64.StandardCall.stepBound, Crypto.BlsFpCanonical.RISCV64.StandardCall.stepBound, Nat.add_assoc]
    omega
  refine ⟨outA, outB, _, ⟨call_replay i.child left ctxA, bound, bytes_result i a left ctxA canA encA replayA,
    replayA.context beforeA, ⟨a₀, a₁, a₂, a₃, a₄, p, q, r, s', rfl, _, replayA⟩⟩,
    ⟨call_replay i.child right ctxB, bound, bytes_result i b right ctxB canB encB replayB,
      replayB.context beforeB, ⟨b₀, b₁, b₂, b₃, b₄, p', q', r', t', equality, _, replayB⟩⟩⟩

theorem AfterBytes.keeps_stack_slice {base : Addr} {c : Invocation base} {i : Coefficient} {s t : CPU}
    (stage : AfterBytes i base c.cpu s t) (offset size : Nat) (begins : 1648 ≤ offset)
    (fits : offset + size ≤ 1968) (p : Addr) (held : (regionSlice (frame c.cpu) offset size).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have safe : (leafStack c.cpu).Disjoint (regionSlice (frame c.cpu) offset size) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by omega) fits
  apply stage.unchanged p
  · exact fun h => c.stackOutput p
      ⟨regionSlice_inside _ _ _ (frame_valid c) fits p held, i.destination_inside c p h⟩
  · exact fun h => safe p ⟨h, held⟩

theorem AfterBytes.keeps_low {base : Addr} {c : Invocation base} {s t : CPU}
    (stage : AfterBytes .high base c.cpu s t) :
    readLimbs t.mem (Coefficient.low.source c.cpu).base = readLimbs s.mem (Coefficient.low.source c.cpu).base := by
  apply Crypto.BlsFp2Mul.read_field_agree _ (regionSlice_valid _ 1648 48 (frame_valid c) (by decide : 1648+48 ≤ 1968))
  exact fun p held => stage.keeps_stack_slice 1648 48 (by decide) (by decide) p held

theorem AfterBytes.keeps_y {base : Addr} {c : Invocation base} {i : Coefficient} {s t : CPU}
    (stage : AfterBytes i base c.cpu s t) :
    readCoordinate t (affineY c.cpu).base = readCoordinate s (affineY c.cpu).base := by
  have lo : readLimbs t.mem (affineY c.cpu).base = readLimbs s.mem (affineY c.cpu).base := by
    apply Crypto.BlsFp2Mul.read_field_agree _ (regionSlice_valid _ 1744 48 (frame_valid c) (by decide : 1744+48 ≤ 1968))
    exact fun p held => stage.keeps_stack_slice 1744 48 (by decide) (by decide) p held
  have address : (affineY c.cpu).base + 48#64 = (regionSlice (frame c.cpu) 1792 48).base := by
    unfold affineY regionSlice
    rw [BitVec.add_assoc]
    rfl
  have hi : readLimbs t.mem ((affineY c.cpu).base + 48#64) =
      readLimbs s.mem ((affineY c.cpu).base + 48#64) := by
    rw [address]
    apply Crypto.BlsFp2Mul.read_field_agree _ (regionSlice_valid _ 1792 48 (frame_valid c) (by decide : 1792+48 ≤ 1968))
    exact fun p held => stage.keeps_stack_slice 1792 48 (by decide) (by decide) p held
  unfold readCoordinate
  rw [lo, hi]

theorem AfterBytes.keeps_high {base : Addr} {c : Invocation base} {s t : CPU}
    (stage : AfterBytes .low base c.cpu s t) :
    readLimbs t.mem (Coefficient.high.destination c.cpu).base =
      readLimbs s.mem (Coefficient.high.destination c.cpu).base := by
  apply Crypto.BlsFp2Mul.read_field_agree _ (regionSlice_valid _ 0 48 c.outputWindow.extent (by decide : 0+48 ≤ 96))
  intro p held
  have apart : (Coefficient.high.destination c.cpu).Disjoint (Coefficient.low.destination c.cpu) :=
    regionSlices_disjoint _ 0 48 48 48 c.outputWindow.extent (by decide) (by decide : 48+48 ≤ 96)
  exact stage.unchanged p (fun h => apart p ⟨held, h⟩)
    (fun h => c.stackOutput p ⟨leaf_stack_inside c p h, Coefficient.high.destination_inside c p held⟩)

private theorem high_source (c : CPU) : (Coefficient.high.source c).base = (affineArea c).base + 48#64 := by
  change (affineX1 c).base = _
  rw [affine_x1_eq, affine_area_eq]

private theorem low_source (c : CPU) : (Coefficient.low.source c).base = (affineArea c).base := by rfl

set_option maxRecDepth 19000 in
set_option maxHeartbeats 5500000 in
theorem through_bytes {base : Addr} (a b : Invocation base) (pub : SamePublic a.cpu b.cpu)
    {s t : CPU} (left : AfterAffine base a.cpu s) (right : AfterAffine base b.cpu t)
    (ctxA : Context a s) (ctxB : Context b t) :
    ∃ highA highB lowA lowB highEvents lowEvents,
      ByteRun a .high s highA (observations Callee.toHigh.segment s) highEvents ∧
      ByteRun b .high t highB (observations Callee.toHigh.segment t) highEvents ∧
      ByteRun a .low highA lowA (observations Callee.toLow.segment highA) lowEvents ∧
      ByteRun b .low highB lowB (observations Callee.toLow.segment highB) lowEvents := by
  have la := affine_encoding left
  have rb := affine_encoding right
  have hiA : (readLimbs s.mem (Coefficient.high.source a.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [high_source]
    simpa only [Crypto.BlsFpNeg.Valid, affineWords, readCoordinate, ofLE_words] using la.1.2
  have hiB : (readLimbs t.mem (Coefficient.high.source b.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [high_source]
    simpa only [Crypto.BlsFpNeg.Valid, affineWords, readCoordinate, ofLE_words] using rb.1.2
  obtain ⟨p, q, seenHigh, upperA, upperB⟩ := bytes_pair .high a b pub left.cursor right.cursor ctxA ctxB
    hiA hiB (by rw [high_source]; exact la.2.2.1) (by rw [high_source]; exact rb.2.2.1)
  have loA : (readLimbs p.mem (Coefficient.low.source a.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [upperA.facts.keeps_low, low_source]
    simpa only [Crypto.BlsFpNeg.Valid, affineWords, readCoordinate, ofLE_words] using la.1.1
  have loB : (readLimbs q.mem (Coefficient.low.source b.cpu).base).value < Crypto.BlsFpNeg.modulus := by
    rw [upperB.facts.keeps_low, low_source]
    simpa only [Crypto.BlsFpNeg.Valid, affineWords, readCoordinate, ofLE_words] using rb.1.1
  obtain ⟨v, w, seenLow, lowerA, lowerB⟩ := bytes_pair .low a b pub upperA.facts.cursor upperB.facts.cursor
    upperA.context upperB.context loA loB
    (by rw [upperA.facts.keeps_low, low_source]; exact la.2.2.2.1)
    (by rw [upperB.facts.keeps_low, low_source]; exact rb.2.2.2.1)
  exact ⟨p,q,v,w,seenHigh,seenLow,upperA,upperB,lowerA,lowerB⟩

end Crypto.BlsG2Compress.RISCV64
