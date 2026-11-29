import Proofs.HKDFSHA256.MemoryFrame

namespace Crypto.HKDFSHA256

open Crypto.Baseline Crypto.Reference Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

set_option maxHeartbeats 3400000

def headerTag (b : ExpandBuffers) (info : ByteList) (iteration : Nat) (m : Arm64.Memory) : Arm64.Memory :=
  m.write8 (b.scratch.base + BitVec.ofNat 64 (128 + info.bytes.size)) (UInt8.ofNat (iteration + 1)).toBitVec

def headerOffset (iteration : Nat) : Address := BitVec.ofNat 64 (if iteration = 0 then 56 else 24)
def headerCount (info : ByteList) (iteration : Nat) : Address :=
  BitVec.ofNat 64 (64 + ((if iteration = 0 then 0 else 32) + info.bytes.size + 1))

def writtenHeaders (b : ExpandBuffers) (info : ByteList) (iteration : Nat) (m : Arm64.Memory) : Arm64.Memory :=
  ((headerTag b info iteration m).write64 (b.scratch.base + 16#64) (headerOffset iteration)).write64
    (b.scratch.base + 24#64) (headerCount info iteration)

structure HeaderCells (b : ExpandBuffers) (info : ByteList) (iteration : Nat) (before after : Arm64.Memory) : Prop where
  offset : after.read64 (b.scratch.base + 16#64) = headerOffset iteration
  count : after.read64 (b.scratch.base + 24#64) = headerCount info iteration
  tag : after.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size) =
    (UInt8.ofNat (iteration + 1)).toBitVec
  frame : MemoryFrame (fun p => (regionSlice b.scratch (128 + info.bytes.size) 1).Contains p ∨
    (regionSlice b.scratch 16 16).Contains p) before after

private theorem header_word_written (m : Arm64.Memory) (p v : Address) : (m.write64 p v).read64 p = v := by
  simpa only [writeWords, BitVec.ofNat_mul, BitVec.mul_zero, BitVec.add_zero] using
    writeWords_word m p (fun _ => v) 1 0 (by decide) (by decide)

theorem written_headers_cells (b : ExpandBuffers) (info : ByteList) (iteration : Nat) (m : Arm64.Memory)
    (valid : b.scratch.Valid) (capacity : 129 + info.bytes.size ≤ b.scratch.bytes) :
    HeaderCells b info iteration m (writtenHeaders b info iteration m) := by
  let tagCell := regionSlice b.scratch (128 + info.bytes.size) 1
  let headers := regionSlice b.scratch 16 16
  let tagWord := (UInt8.ofNat (iteration + 1)).toBitVec
  let offWord := headerOffset iteration
  let countWord := headerCount info iteration
  let taggedMem := m.write8 tagCell.base tagWord
  let offsetMem := taggedMem.write64 headers.base offWord
  let final := offsetMem.write64 (b.scratch.base + 24#64) countWord
  have tagValid : tagCell.Valid := regionSlice_valid _ _ _ valid (by omega)
  have headersValid : headers.Valid := regionSlice_valid _ _ _ valid (by omega)
  have tagFrame : MemoryFrame tagCell.Contains m taggedMem := by
    simpa only [BitVec.add_zero] using byte_write_frame m tagCell 0 tagWord tagValid (by change 0 < 1; decide)
  have header1 : MemoryFrame headers.Contains taggedMem offsetMem := by
    simpa only [BitVec.add_zero] using word_write_frame taggedMem headers 0 offWord headersValid (by change 8 ≤ 16; decide)
  have header2 : MemoryFrame (regionSlice b.scratch 24 8).Contains offsetMem final := by
    simpa only [BitVec.add_zero] using word_write_frame offsetMem (regionSlice b.scratch 24 8) 0 countWord
      (regionSlice_valid _ _ _ valid (by omega)) (by change 8 ≤ 8; decide)
  have tailSubset (p : Address) (on : (regionSlice b.scratch 24 8).Contains p) : headers.Contains p :=
    Crypto.HMACSHA256.regionSlice_subset _ 24 8 16 16 valid (by decide) (by decide) (by omega) p on
  change HeaderCells b info iteration m final
  refine ⟨?_, ?_, ?_, ?_⟩
  · have keep := header2.read_word (regionSlice b.scratch 16 8)
      (regionSlice_valid _ _ _ valid (by omega)) (fun p present => by
        intro overlap
        exact regionSlices_disjoint _ 16 8 24 8 valid (by decide) (by omega) p ⟨present, overlap⟩)
      0 (by change 8 ≤ 8; decide)
    have kept : final.read64 (b.scratch.base + 16#64) = offsetMem.read64 headers.base := by
      simpa only [BitVec.add_zero] using keep
    exact kept.trans (header_word_written _ _ _)
  · exact header_word_written _ _ _
  · have outside (p : Address) (on : tagCell.Contains p) : ¬ headers.Contains p :=
      fun hit => regionSlices_disjoint _ 16 16 (128 + info.bytes.size) 1 valid
        (by omega) (by omega) p ⟨hit, on⟩
    have tagPresent : tagCell.Contains tagCell.base := by
      have h := caller_region_contains_offset tagCell tagValid 0 (by change 0 < 1; decide)
      simpa only [BitVec.add_zero] using h
    have h := (header1.append (header2.widen tailSubset)).read8
      (p := tagCell.base) (fun hit => outside _ tagPresent (hit.elim id id))
    rw [show b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size = tagCell.base from
      by simp only [tagCell, regionSlice, BitVec.ofNat_add, BitVec.add_assoc]]
    rw [h]
    change (m.write8 tagCell.base tagWord).read8 tagCell.base = tagWord
    simp only [Arm64.Memory.read8, Arm64.Memory.write8, if_true]
  · intro p away
    exact ((tagFrame.append header1).append header2) p (by
      rintro ((h | h) | h)
      · exact away (.inl h)
      · exact away (.inr h)
      · exact away (.inr (tailSubset p h)))

end Crypto.HKDFSHA256
