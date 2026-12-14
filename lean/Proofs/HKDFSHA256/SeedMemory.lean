import Proofs.HKDFSHA256.MemoryFrame

namespace Crypto.HKDFSHA256

open Crypto.Baseline Crypto.Reference Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

def expandScratchWritten (b : ExpandBuffers) (info : ByteList) : Region :=
  regionSlice b.scratch 8 (121 + info.bytes.size)

def expandOutputWritten (b : ExpandBuffers) (length : Nat) : Region :=
  regionSlice b.output 8 (16 + length)

structure ExpandRoom (b : ExpandBuffers) (info : ByteList) (length : Nat) : Prop where
  lengthBound : length ≤ hkdfMaxLength
  scratch : hkdfExpandScratchRequired info ≤ b.scratch.bytes
  output : hkdfExpandOutputRequired length ≤ b.output.bytes

theorem expand_room_of_status {b prk info length}
    (ok : (hkdfExpand prk info length b.scratch.bytes b.output.bytes).status = 0) :
    ExpandRoom b info length := by
  unfold hkdfExpand at ok
  split at ok
  · contradiction
  next notLong =>
    split at ok
    · contradiction
    next capacities =>
      exact ⟨Nat.le_of_not_gt notLong, Nat.le_of_not_gt (fun short => capacities (.inl short)),
        Nat.le_of_not_gt (fun short => capacities (.inr short))⟩

def seedHeaderMemory (b : ExpandBuffers) (length : Nat) (m : Arm64.Memory) : Arm64.Memory :=
  ((m.write64 (b.output.base + 8#64) 24#64).write64
    (b.output.base + 16#64) (BitVec.ofNat 64 length)).write64
    (b.scratch.base + 8#64) (BitVec.ofNat 64 (b.scratch.bytes - 8))

structure SeedMemory (b : ExpandBuffers) (info : ByteList) (length : Nat)
    (before ready after : Arm64.Memory) : Prop where
  scratchSize : after.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8)
  outputSize : after.read64 b.output.base = BitVec.ofNat 64 b.output.bytes
  outputOffset : after.read64 (b.output.base + 8#64) = 24#64
  outputCount : after.read64 (b.output.base + 16#64) = BitVec.ofNat 64 length
  infoStable : ∀ i : Fin info.bytes.size,
    after.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val) =
      ready.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 i.val)
  exactFrame : ∀ p, ¬ b.stack.Contains p → ¬ (regionSlice b.scratch 8 8).Contains p →
    ¬ (regionSlice b.scratch 128 info.bytes.size).Contains p →
    ¬ (expandOutputWritten b length).Contains p → after.cells p = before.cells p
  stackStable : ∀ p, b.stack.Contains p → after.cells p = ready.cells p
  frame : ∀ p, ¬ b.stack.Contains p → ¬ (expandScratchWritten b info).Contains p →
    ¬ (expandOutputWritten b length).Contains p → after.cells p = before.cells p

private theorem word_at_write (m : Arm64.Memory) (a v : Address) :
    (m.write64 a v).read64 a = v := by
  simpa [writeWords] using (writeWords_word m a (fun _ => v) 1 0 (by decide) (by decide))

theorem seed_header_memory {b prk info length code before ready}
    (valid : b.Valid code) (data : ExpandData b before prk info length) (room : ExpandRoom b info length)
    (frame : MemoryFrame (fun p => b.stack.Contains p ∨ (regionSlice b.scratch 128 info.bytes.size).Contains p)
      before ready) :
    (((ready.write64 (b.output.base + 8#64) 24#64).write64 (b.output.base + 16#64)
      (BitVec.ofNat 64 length)).read64 b.scratch.base - 8#64 = BitVec.ofNat 64 (b.scratch.bytes - 8)) ∧
      SeedMemory b info length before ready (seedHeaderMemory b length ready) := by
  let outputFirst := regionSlice b.output 8 8
  let outputSecond := regionSlice b.output 16 8
  let seedScratch := regionSlice b.scratch 8 8
  let infoRegion := regionSlice b.scratch 128 info.bytes.size
  let withOffset := ready.write64 (b.output.base + 8#64) 24#64
  let withCount := withOffset.write64 (b.output.base + 16#64) (BitVec.ofNat 64 length)
  let withScratch := seedHeaderMemory b length ready
  have scratchSize : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have outputSize : 24 + length ≤ b.output.bytes := room.output
  have infoWithin (p : Address) (h : infoRegion.Contains p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ valid.scratch (by omega) p h
  have capAt : ready.read64 b.scratch.base = BitVec.ofNat 64 b.scratch.bytes := by
    have kept := frame.read_word (regionSlice b.scratch 0 8)
      (regionSlice_valid _ _ _ valid.scratch (by omega)) (fun p inside hit => by
      cases hit with
      | inl stack => exact valid.stackScratch p ⟨stack, regionSlice_inside _ _ _ valid.scratch (by omega) p inside⟩
      | inr payload =>
        exact regionSlices_disjoint _ _ _ _ _ valid.scratch (by decide : 0 + 8 ≤ 128) (by omega) p ⟨inside, payload⟩)
      0 (by change 8 ≤ 8; decide)
    have h : ready.read64 b.scratch.base = before.read64 b.scratch.base := by simpa [regionSlice] using kept
    exact h.trans data.scratchBytes
  have outAt : ready.read64 b.output.base = BitVec.ofNat 64 b.output.bytes := by
    have kept := frame.read_word b.output valid.output (fun p present hit => by
      cases hit with
      | inl stack => exact valid.stackOutput p ⟨stack, present⟩
      | inr payload => exact valid.scratchOutput p ⟨infoWithin p payload, present⟩) 0 (by omega)
    have h : ready.read64 b.output.base = before.read64 b.output.base := by simpa using kept
    exact h.trans data.outputBytes
  have firstValid : outputFirst.Valid := regionSlice_valid _ _ _ valid.output (by omega)
  have secondValid : outputSecond.Valid := regionSlice_valid _ _ _ valid.output (by omega)
  have seedValid : seedScratch.Valid := regionSlice_valid _ _ _ valid.scratch (by omega)
  have f1 : MemoryFrame outputFirst.Contains ready withOffset := by
    simpa only [BitVec.add_zero] using word_write_frame ready outputFirst 0 24#64 firstValid (by change 8 ≤ 8; decide)
  have f2 : MemoryFrame outputSecond.Contains withOffset withCount := by
    simpa only [BitVec.add_zero] using
      word_write_frame withOffset outputSecond 0 (BitVec.ofNat 64 length) secondValid (by change 8 ≤ 8; decide)
  have f3 : MemoryFrame seedScratch.Contains withCount withScratch := by
    simpa only [BitVec.add_zero] using
      word_write_frame withCount seedScratch 0 (BitVec.ofNat 64 (b.scratch.bytes - 8)) seedValid (by change 8 ≤ 8; decide)
  have endWrites := (f1.append f2).append f3
  have firstInside (p : Address) : outputFirst.Contains p → b.output.Contains p :=
    regionSlice_inside _ _ _ valid.output (by omega) p
  have secondInside (p : Address) : outputSecond.Contains p → b.output.Contains p :=
    regionSlice_inside _ _ _ valid.output (by omega) p
  have seedInside (p : Address) : seedScratch.Contains p → b.scratch.Contains p :=
    regionSlice_inside _ _ _ valid.scratch (by omega) p
  have capIsolated : withCount.read64 b.scratch.base = ready.read64 b.scratch.base := by
    have kept := (f1.append f2).read_word b.scratch valid.scratch (fun p hit => by
      rintro (first | second)
      · exact valid.scratchOutput p ⟨hit, firstInside p first⟩
      · exact valid.scratchOutput p ⟨hit, secondInside p second⟩) 0 (by omega)
    simpa only [BitVec.add_zero] using kept
  refine ⟨?_, ⟨word_at_write _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · change withCount.read64 b.scratch.base - 8#64 = _
    rw [capIsolated, capAt, BitVec.ofNat_sub_ofNat_of_le b.scratch.bytes 8 (by decide) data.scratchMin]
  · have kept := endWrites.read_word (regionSlice b.output 0 8)
      (regionSlice_valid _ _ _ valid.output (by omega)) (fun p on => by
        rintro ((first | second) | scratch)
        · exact regionSlices_disjoint _ _ _ _ _ valid.output (by decide : 0 + 8 ≤ 8) (by omega) p ⟨on, first⟩
        · exact regionSlices_disjoint _ _ _ _ _ valid.output (by decide : 0 + 8 ≤ 16) (by omega) p ⟨on, second⟩
        · exact valid.scratchOutput p ⟨seedInside p scratch,
            regionSlice_inside _ _ _ valid.output (by omega) p on⟩)
      0 (by change 8 ≤ 8; decide)
    have same : withScratch.read64 b.output.base = ready.read64 b.output.base := by
      simpa only [regionSlice, BitVec.add_zero] using kept
    exact same.trans outAt
  · have kept := (f2.append f3).read_word outputFirst firstValid (fun p on => by
      rintro (next | scratch)
      · exact regionSlices_disjoint _ _ _ _ _ valid.output (by decide : 8 + 8 ≤ 16) (by omega) p ⟨on, next⟩
      · exact valid.scratchOutput p ⟨seedInside p scratch, firstInside p on⟩) 0 (by change 8 ≤ 8; decide)
    have same : withScratch.read64 (b.output.base + 8#64) = withOffset.read64 (b.output.base + 8#64) := by
      simpa only [outputFirst, regionSlice, BitVec.add_zero] using kept
    exact same.trans (word_at_write _ _ _)
  · have kept := f3.read_word outputSecond secondValid (fun p on hit =>
      valid.scratchOutput p ⟨seedInside p hit, secondInside p on⟩) 0 (by change 8 ≤ 8; decide)
    have same : withScratch.read64 (b.output.base + 16#64) = withCount.read64 (b.output.base + 16#64) := by
      simpa only [outputSecond, regionSlice, BitVec.add_zero] using kept
    exact same.trans (word_at_write _ _ _)
  · intro i
    apply endWrites.read8
    have copy := caller_region_contains_offset infoRegion (regionSlice_valid _ _ _ valid.scratch (by omega)) i.val i.isLt
    have hit := infoWithin _ copy
    rintro ((a | b') | h)
    · exact valid.scratchOutput _ ⟨hit, firstInside _ a⟩
    · exact valid.scratchOutput _ ⟨hit, secondInside _ b'⟩
    · exact regionSlices_disjoint _ _ _ _ _ valid.scratch (by decide : 8 + 8 ≤ 128) (by omega) _ ⟨h, copy⟩
  · intro p noStack noHeader noInfo noOutput
    apply Eq.trans (endWrites p _) (frame p _)
    · rintro ((first | second) | scratch)
      · exact noOutput (regionSlice_subset _ 8 8 8 (16 + length) valid.output (by decide) (by omega) (by omega) p first)
      · exact noOutput (regionSlice_subset _ 16 8 8 (16 + length) valid.output (by decide) (by omega) (by omega) p second)
      · exact noHeader scratch
    · exact fun h => h.elim noStack noInfo
  · intro p stack
    apply endWrites p
    rintro ((a | b') | h)
    · exact valid.stackOutput p ⟨stack, firstInside p a⟩
    · exact valid.stackOutput p ⟨stack, secondInside p b'⟩
    · exact valid.stackScratch p ⟨stack, seedInside p h⟩
  · intro p stackOff scratchOff outputOff
    apply Eq.trans (endWrites p _) (frame p _)
    · rintro ((a | b') | h)
      · exact outputOff (regionSlice_subset _ 8 8 8 (16 + length) valid.output (by decide) (by omega) (by omega) p a)
      · exact outputOff (regionSlice_subset _ 16 8 8 (16 + length) valid.output (by decide) (by omega) (by omega) p b')
      · exact scratchOff (regionSlice_subset _ 8 8 8 (121 + info.bytes.size) valid.scratch
          (by decide) (by omega) (by omega) p h)
    · rintro (stack | payload)
      · exact stackOff stack
      · exact scratchOff (regionSlice_subset _ 128 info.bytes.size 8 (121 + info.bytes.size) valid.scratch
          (by decide) (by omega) (by omega) p payload)

end Crypto.HKDFSHA256
