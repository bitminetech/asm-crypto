import Proofs.HKDFSHA256.SeedMemory

namespace Crypto.HKDFSHA256

set_option maxHeartbeats 2200000

open Crypto.ARM64.Imported Crypto.Baseline Crypto.Reference Crypto.HMACSHA256 EthLib.Cryptography.Hash

def iterationHeader (b : ExpandBuffers) : Region := regionSlice b.scratch 16 16
def iterationCounter (b : ExpandBuffers) (info : ByteList) : Region := regionSlice b.scratch (128 + info.bytes.size) 1
def iterationPrevious (b : ExpandBuffers) (i : Nat) : Region := regionSlice b.scratch 96 (if i = 0 then 0 else 32)
def iterationPadOffset (i : Nat) : Nat := if i = 0 then 64 else 32
def iterationPad (b : ExpandBuffers) (i : Nat) : Region := regionSlice b.scratch (iterationPadOffset i) 64

def InnerWrites (b : ExpandBuffers) (info : ByteList) (i : Nat) (p : Address) : Prop :=
  ((iterationCounter b info).Contains p ∨ (iterationHeader b).Contains p) ∨
    (iterationPrevious b i).Contains p ∨ (iterationPad b i).Contains p

theorem ipad_key_byte (prk : ByteList) (i : Fin 64) :
    (hmacKey prk)[i.val].toBitVec ^^^ (0x3636363636363636#64).extractLsb' (8 * (i.val % 8)) 8 =
      (Hmac.xorPad (Hmac.blockKey prk.bytes) Hmac.IPAD)[i.val]!.toBitVec := by
  have constant : ∀ j : Fin 8, (0x3636363636363636#64).extractLsb' (8 * j.val) 8 = Hmac.IPAD.toBitVec := by
    decide +kernel
  rw [constant ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩, ← pack_hmacKey]
  have fits : i.val < (EthLib.Base.packBytes (hmacKey prk)).size := by
    change i.val < (hmacKey prk).toArray.size
    simpa only [Vector.size_toArray] using i.isLt
  rw [getElem!_pos _ _ (by rw [Hmac.xorPad_size]; exact fits), Hmac.xorPad_getElem fits]
  rfl

theorem inner_writes_subset {b info length code} (valid : b.Valid code) (room : ExpandRoom b info length)
    (i : Nat) (p : Address) (hit : InnerWrites b info i p) : (expandScratchWritten b info).Contains p := by
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have old : (if i = 0 then 0 else 32) ≤ 32 := by split <;> decide
  have pad : 32 ≤ iterationPadOffset i ∧ iterationPadOffset i + 64 ≤ 128 := by
    unfold iterationPadOffset
    split <;> decide
  rcases hit with (count | header) | previous | ipad
  · exact regionSlice_subset _ (128 + info.bytes.size) 1 8 (121 + info.bytes.size) valid.scratch
      (by omega) (by omega) (by omega) p count
  · exact regionSlice_subset _ 16 16 8 (121 + info.bytes.size) valid.scratch (by omega) (by omega) (by omega) p header
  · exact regionSlice_subset _ 96 _ 8 (121 + info.bytes.size) valid.scratch (by omega) (by omega) (by omega) p previous
  · exact regionSlice_subset _ (iterationPadOffset i) 64 8 (121 + info.bytes.size) valid.scratch
      (by omega) (by omega) (by omega) p ipad

theorem inner_writes_disjoint_info {b info length code} (valid : b.Valid code) (room : ExpandRoom b info length)
    (i : Nat) (j : Fin info.bytes.size) :
    ¬ InnerWrites b info i (b.scratch.base + 128#64 + BitVec.ofNat 64 j.val) := by
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  let payload := regionSlice b.scratch 128 info.bytes.size
  have atByte : payload.Contains (b.scratch.base + 128#64 + BitVec.ofNat 64 j.val) :=
    caller_region_contains_offset payload (regionSlice_valid _ _ _ valid.scratch (by omega)) _ j.isLt
  have old : (if i = 0 then 0 else 32) ≤ 32 := by split <;> decide
  have pad : iterationPadOffset i + 64 ≤ 128 := by unfold iterationPadOffset; split <;> decide
  rintro ((count | header) | previous | ipad)
  · exact regionSlices_disjoint _ 128 info.bytes.size (128 + info.bytes.size) 1 valid.scratch (by omega) (by omega) _
      ⟨atByte, count⟩
  · exact regionSlices_disjoint _ 16 16 128 info.bytes.size valid.scratch (by omega) (by omega) _ ⟨header, atByte⟩
  · exact regionSlices_disjoint _ 96 _ 128 info.bytes.size valid.scratch (by omega) (by omega) _ ⟨previous, atByte⟩
  · exact regionSlices_disjoint _ (iterationPadOffset i) 64 128 info.bytes.size valid.scratch
      (by omega) (by omega) _ ⟨ipad, atByte⟩

theorem inner_writes_disjoint_size {b info length code} (valid : b.Valid code) (room : ExpandRoom b info length)
    (i : Nat) (p : Address) (on : (regionSlice b.scratch 8 8).Contains p) : ¬ InnerWrites b info i p := by
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have old : (if i = 0 then 0 else 32) ≤ 32 := by split <;> decide
  have pad : 32 ≤ iterationPadOffset i ∧ iterationPadOffset i + 64 ≤ 128 := by
    unfold iterationPadOffset
    split <;> decide
  rintro ((counter | header) | prev | ipad)
  · exact regionSlices_disjoint _ 8 8 (128 + info.bytes.size) 1 valid.scratch (by omega) (by omega) p ⟨on, counter⟩
  · exact regionSlices_disjoint _ 8 8 16 16 valid.scratch (by omega) (by omega) p ⟨on, header⟩
  · exact regionSlices_disjoint _ 8 8 96 _ valid.scratch (by omega) (by omega) p ⟨on, prev⟩
  · exact regionSlices_disjoint _ 8 8 (iterationPadOffset i) 64 valid.scratch
      (by omega) (by omega) p ⟨on, ipad⟩

/-- The three native implementations write identical inner requests.
Separate byte-level evidence for each write keeps the common encoding proof
independent of instruction scheduling and unaligned memory semantics. -/
theorem encode_written_message {b code prk info length i head header previous out}
    (valid : b.Valid code) (room : ExpandRoom b info length)
    (headerFrame : MemoryFrame (fun p => (iterationCounter b info).Contains p ∨ (iterationHeader b).Contains p)
      head header)
    (offset : header.read64 (b.scratch.base + 16#64) = BitVec.ofNat 64 (if i = 0 then 56 else 24))
    (count : header.read64 (b.scratch.base + 24#64) =
      BitVec.ofNat 64 (64 + ((if i = 0 then 0 else 32) + info.bytes.size + 1)))
    (tag : header.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size) = (UInt8.ofNat (i + 1)).toBitVec)
    (prevFrame : MemoryFrame (iterationPrevious b i).Contains header previous)
    (prevAt : ∀ j : Fin (Hkdf.block prk.bytes info.bytes i).size,
      previous.read8 (b.scratch.base + 96#64 + BitVec.ofNat 64 j.val) = (Hkdf.block prk.bytes info.bytes i)[j.val]!.toBitVec)
    (padFrame : MemoryFrame (iterationPad b i).Contains previous out)
    (ipadAt : ∀ j : Fin 64, out.read8 ((iterationPad b i).base + BitVec.ofNat 64 j.val) =
      (Hmac.xorPad (Hmac.blockKey prk.bytes) Hmac.IPAD)[j.val]!.toBitVec)
    (capacity : head.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8))
    (payload : ∀ j : Fin info.bytes.size, head.read8 (b.scratch.base + 128#64 + BitVec.ofNat 64 j.val) =
      info.bytes[j.val]!.toBitVec) :
    EncodedByteList out (b.scratch.base + 8#64) (hkdfBlockInner prk info i b.scratch.bytes) ∧
      MemoryFrame (InnerWrites b info i) head out := by
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  have old : (if i = 0 then 0 else 32) ≤ 32 := by split <;> decide
  have pad : 32 ≤ iterationPadOffset i ∧ iterationPadOffset i + 64 ≤ 128 := by
    unfold iterationPadOffset
    split <;> decide
  have frame : MemoryFrame (InnerWrites b info i) head out := (headerFrame.append (prevFrame.append padFrame))
  have headerStill (off : Nat) (fits : off + 8 ≤ 32) :
      out.read64 (b.scratch.base + BitVec.ofNat 64 off) = header.read64 (b.scratch.base + BitVec.ofNat 64 off) := by
    have h := (prevFrame.append padFrame).read_word (regionSlice b.scratch off 8)
      (regionSlice_valid _ _ _ valid.scratch (by omega)) (fun p on => by
        rintro (past | padCell)
        · exact regionSlices_disjoint _ off 8 96 _ valid.scratch (by omega) (by omega) p ⟨on, past⟩
        · exact regionSlices_disjoint _ off 8 (iterationPadOffset i) 64 valid.scratch (by omega) (by omega) p ⟨on, padCell⟩)
      0 (by change 8 ≤ 8; decide)
    simpa only [BitVec.add_zero] using h
  have tagCell : (iterationCounter b info).Contains (b.scratch.base + 128#64 + BitVec.ofNat 64 info.bytes.size) := by
    have h := caller_region_contains_offset (iterationCounter b info)
      (regionSlice_valid _ _ _ valid.scratch (by omega)) 0 (by change 0 < 1; decide)
    simpa only [iterationCounter, regionSlice, BitVec.add_zero, BitVec.ofNat_add, BitVec.add_assoc] using h
  have beforeSize := frame.read_word (regionSlice b.scratch 8 8) (regionSlice_valid _ _ _ valid.scratch (by omega))
    (inner_writes_disjoint_size valid room i) 0 (by change 8 ≤ 8; decide)
  have n : out.read64 (b.scratch.base + 8#64) = BitVec.ofNat 64 (b.scratch.bytes - 8) := by
    simp only [regionSlice, BitVec.add_zero] at beforeSize
    exact beforeSize.trans capacity
  have word1 : b.scratch.base + 8#64 + 8#64 = b.scratch.base + 16#64 := by rw [BitVec.add_assoc]; rfl
  have word2 : b.scratch.base + 8#64 + 16#64 = b.scratch.base + 24#64 := by rw [BitVec.add_assoc]; rfl
  have prevBase : b.scratch.base + 8#64 + 88#64 = b.scratch.base + 96#64 := by rw [BitVec.add_assoc]; rfl
  have body : b.scratch.base + 8#64 + 120#64 = b.scratch.base + 128#64 := by rw [BitVec.add_assoc]; rfl
  refine ⟨encoded_hkdf_inner out _ prk info i b.scratch.bytes n ?_ ?_ ?_ ?_ ?_ ?_, frame⟩
  · rw [word1]
    exact (headerStill 16 (by decide)).trans offset
  · rw [word2]
    exact (headerStill 24 (by decide)).trans count
  · intro j
    have atPad : (iterationPad b i).base = b.scratch.base + 8#64 + BitVec.ofNat 64 (if i = 0 then 56 else 24) := by
      unfold iterationPad iterationPadOffset regionSlice
      rw [BitVec.add_assoc]
      split <;> rfl
    rw [← atPad]
    exact ipadAt j
  · intro j
    rw [prevBase]
    have bound : j.val < (if i = 0 then 0 else 32) := previous_size _ _ _ ▸ j.isLt
    have on := caller_region_contains_offset (iterationPrevious b i)
      (regionSlice_valid _ _ _ valid.scratch (by omega)) j.val bound
    have apart : iterationPadOffset i + 64 ≤ 96 := by
      by_cases zero : i = 0
      · rw [if_pos zero] at bound
        omega
      · simp [iterationPadOffset, zero]
    exact (padFrame.read8 (fun hit => regionSlices_disjoint _ (iterationPadOffset i) 64 96 _ valid.scratch
      apart (by omega) _ ⟨hit, on⟩)).trans (prevAt j)
  · intro j
    rw [body]
    exact (frame.read8 (inner_writes_disjoint_info valid room i j)).trans (payload j)
  · rw [body]
    exact ((prevFrame.append padFrame).read8 (by
      rintro (prev | ipad)
      · exact regionSlices_disjoint _ 96 _ (128 + info.bytes.size) 1 valid.scratch (by omega) (by omega) _ ⟨prev, tagCell⟩
      · exact regionSlices_disjoint _ (iterationPadOffset i) 64 (128 + info.bytes.size) 1 valid.scratch
          (by omega) (by omega) _ ⟨ipad, tagCell⟩)).trans tag

end Crypto.HKDFSHA256
