import Proofs.Poly1305.ARM64AeadStart

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells)
open Crypto.Reference (ByteList)
open Crypto.ChaCha20 (readBytes)

theorem layout_size_bound {p : Word} {msg : ByteList}
    (extent : (⟨p, msg.size⟩ : Region).Valid) (layout : msg.WellFormed) :
    msg.bytes.size < 2 ^ 64 := by
  change p.toNat + msg.size ≤ 2 ^ 64 at extent
  obtain ⟨off, _, _, len⟩ := layout
  omega

theorem metadata_extent {p : Word} {msg : ByteList}
    (valid : (⟨p, msg.size⟩ : Region).Valid) (layout : msg.WellFormed) :
    (aeadMetadataRegion p).Valid := by
  change p.toNat + 24 ≤ 2 ^ 64
  change p.toNat + msg.size ≤ 2 ^ 64 at valid
  obtain ⟨head, _, part, _⟩ := layout
  omega

theorem payload_extent {p : Word} {msg : ByteList}
    (valid : (⟨p, msg.size⟩ : Region).Valid) (layout : msg.WellFormed) :
    (aeadBytesRegion p msg).Valid := by
  change (p + BitVec.ofNat 64 msg.offset).toNat + msg.bytes.size ≤ 2 ^ 64
  change p.toNat + msg.size ≤ 2 ^ 64 at valid
  obtain ⟨_, _, _, len⟩ := layout
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have base := Nat.mod_le msg.offset (2 ^ 64)
  have added := Nat.mod_le (p.toNat + msg.offset % (2 ^ 64)) (2 ^ 64)
  omega

theorem AeadInvocation.text_extent {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :
    (aeadTextRegion call.cpu call.text).Valid := call.extent _ (by simp [aeadInputRegions])

theorem AeadInvocation.aad_extent {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :
    (aeadAadRegion call.cpu call.aad).Valid := call.extent _ (by simp [aeadInputRegions])

theorem AeadInvocation.text_count_fits {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :
    call.text.bytes.size < 2 ^ 64 := layout_size_bound call.text_extent call.textLayout

theorem AeadInvocation.aad_count_fits {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :
    call.aad.bytes.size < 2 ^ 64 := layout_size_bound call.aad_extent call.aadLayout

theorem AeadInvocation.text_canRead {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) (i n : Nat)
    (inside : i + n ≤ 24) :
    call.cpu.mem.canRead (call.cpu.readReg64 .x2 + BitVec.ofNat 64 i) n = true :=
  caller_region_read _ _ (metadata_extent call.text_extent call.textLayout)
    (call.inputRead _ (by simp [aeadReadRegions])) i n inside

theorem AeadInvocation.aad_canRead {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) (i n : Nat)
    (inside : i + n ≤ 24) :
    call.cpu.mem.canRead (call.cpu.readReg64 .x3 + BitVec.ofNat 64 i) n = true :=
  caller_region_read _ _ (metadata_extent call.aad_extent call.aadLayout)
    (call.inputRead _ (by simp [aeadReadRegions])) i n inside

theorem AeadInvocation.capacity_canRead {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :
    call.cpu.mem.canRead (call.cpu.readReg64 .x4) 8 = true := by
  have valid : (aeadOutputCapacityRegion call.cpu).Valid := by
    have full := call.outputExtent
    change (call.cpu.readReg64 .x4).toNat + 8 ≤ 2 ^ 64
    change (call.cpu.readReg64 .x4).toNat + call.capacity ≤ 2 ^ 64 at full
    have := call.capacityHeader
    omega
  simpa only [aeadOutputCapacityRegion, BitVec.add_zero] using
    caller_region_read _ _ valid call.capacityRead 0 8 (by change 0 + 8 ≤ 8; decide)

theorem AeadInvocation.frame_preserves_inputs {base : Word} {mode : AeadMode} (call : AeadInvocation base mode)
    (r : Region) (member : r ∈ aeadInputRegions call.cpu call.text call.aad) :
    ∀ p, r.Contains p → (frameMem call.cpu 96#64).cells p = call.cpu.mem.cells p := by
  intro p owned
  apply aead_frame_untouched
  apply caller_outside_delta _ call.stackExtent
  intro overlap
  exact call.stackInputs _ member p ⟨overlap, owned⟩

theorem AeadInvocation.frame_text_encoding {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :
    EncodedByteList (frameMem call.cpu 96#64) (call.cpu.readReg64 .x2) call.text :=
  call.textEncoding.preserved call.textLayout (Nat.le_refl _) call.text_extent
    (call.frame_preserves_inputs (aeadTextRegion call.cpu call.text) (by simp [aeadInputRegions]))

theorem AeadInvocation.frame_aad_encoding {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :
    EncodedByteList (frameMem call.cpu 96#64) (call.cpu.readReg64 .x3) call.aad :=
  call.aadEncoding.preserved call.aadLayout (Nat.le_refl _) call.aad_extent
    (call.frame_preserves_inputs (aeadAadRegion call.cpu call.aad) (by simp [aeadInputRegions]))

theorem AeadInvocation.frame_capacity {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) :
    (frameMem call.cpu 96#64).read64 (call.cpu.readReg64 .x4) = BitVec.ofNat 64 call.capacity := by
  trans call.cpu.mem.read64 (call.cpu.readReg64 .x4)
  · apply read64_eq_of_cells
    intro i
    apply aead_frame_untouched
    apply caller_outside_delta _ call.stackExtent
    intro overlap
    have fits : i.val < call.capacity := i.isLt.trans_le call.capacityHeader
    exact call.stackOutput _ ⟨overlap, caller_region_contains_offset _ call.outputExtent i.val fits⟩
  · exact call.capacityEncoding

end Crypto.Poly1305.ARM64
