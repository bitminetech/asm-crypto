import Proofs.AES128GCMAE.X86OutputEncoding

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.HMACSHA256 (EncodedByteList appended_bytes regionSlice regionSlice_valid regionSlice_subset regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Reference (ByteList gcmRequired gcmCiphertext_size gcmTag gcmSeal gcmSeal_size aes128Expand)

private theorem header_differs {base : Val} (call : Invocation base) {s : Cpu} (work : WorkRegisters call.cpu s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (p : Val) (away : ¬(headerRegion call).Contains p) : (writeOutput s).read p = (writeTag s).read p := by
  have extent := output_size call room
  have keep (off : Nat) (lo : 8 ≤ off) (hi : off + 8 ≤ 24) (m : Mem) (v : Val) :=
    write_word_keeps call off (by omega) m v p (fun h =>
      away (regionSlice_subset _ _ _ _ _ call.outputAccess.valid lo hi (by change 24 ≤ call.outputExtent; omega) p h))
  unfold writeOutput
  rw [work.output, keep 16 (by decide) (by decide), keep 8 (by decide) (by decide)]

private theorem tag_differs {base : Val} (call : Invocation base) {s : Cpu} (work : WorkRegisters call.cpu s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (p : Val) (away : ¬(tagRegion call).Contains p) : (writeTag s).read p = s.mem.read p := by
  have extent := output_size call room
  have keep (off : Nat) (lo : 24 + call.plaintext.bytes.size ≤ off) (hi : off + 8 ≤ 40 + call.plaintext.bytes.size)
      (m : Mem) (v : Val) := write_word_keeps call off (by omega) m v p (fun h =>
        away (regionSlice_subset _ _ _ _ _ call.outputAccess.valid lo (by omega) (by exact extent) p h))
  unfold writeTag
  rw [tag_position call work]
  change ((s.mem.writeSize .q (call.cpu.regs.get .r8 + BitVec.ofNat 64 (24 + call.plaintext.bytes.size)) _).writeSize .q
    (call.cpu.regs.get .r8 + BitVec.ofNat 64 (24 + call.plaintext.bytes.size) + 8#64) _).read p = _
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add,
    keep (24 + call.plaintext.bytes.size + 8) (by omega) (by omega),
    keep (24 + call.plaintext.bytes.size) (by omega) (by omega)]

attribute [local irreducible] Mem.writeSize Mem.readSize

set_option maxRecDepth 10500 in
set_option maxHeartbeats 3600000 in
private theorem written_payload {base : Val} (call : Invocation base) {s : Cpu}
    (hash : HashState call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    let packed := gcmSeal call.key call.iv call.plaintext.bytes call.associated.bytes
    ∀ i : Fin packed.size,
      (byteView (writeOutput s)).read8 (call.cpu.regs.get .r8 + BitVec.ofNat 64 (24 + i.val)) = packed[i.val]!.toBitVec := by
  let ct := referenceCiphertext call
  let tag := gcmTag (aes128Expand call.key) call.iv call.associated.bytes ct
  let tagBytes : ByteArray := ⟨tag.toArray⟩
  let target := call.cpu.regs.get .r8 + 24#64
  have extent := output_size call room
  have length : ct.size = call.plaintext.bytes.size := gcmCiphertext_size _ _ _
  have ciphertext (i : Fin ct.size) : (byteView (writeOutput s)).read8 (target + BitVec.ofNat 64 i.val) = ct[i.val]!.toBitVec := by
    have fits : i.val < call.plaintext.bytes.size := by simpa only [length] using i.isLt
    let p := target + BitVec.ofNat 64 i.val
    have there : (ciphertextPayload call).Contains p :=
      caller_region_contains_offset _ (ciphertext_payload_geometry call room).1 i.val fits
    have noHeader : ¬(headerRegion call).Contains p := fun hit =>
      regionSlices_disjoint _ 8 16 24 call.plaintext.bytes.size call.outputAccess.valid (by decide)
        (by change 24 + call.plaintext.bytes.size ≤ call.outputExtent; omega) p ⟨hit, there⟩
    have noTag : ¬(tagRegion call).Contains p := fun hit =>
      regionSlices_disjoint _ 24 call.plaintext.bytes.size (24 + call.plaintext.bytes.size) 16 call.outputAccess.valid
        le_rfl extent p ⟨there, hit⟩
    rw [byteView_read, header_differs call hash.work room p noHeader, tag_differs call hash.work room p noTag, getElem!_pos ct i.val i.isLt]
    exact hash.bytes i.val fits
  have authenticator (i : Fin tagBytes.size) :
      (byteView (writeOutput s)).read8 (target + BitVec.ofNat 64 ct.size + BitVec.ofNat 64 i.val) = tagBytes[i.val]!.toBitVec := by
    have fits : i.val < 16 := by simpa only [tagBytes, ByteArray.size, Vector.size_toArray] using i.isLt
    have pos : target + BitVec.ofNat 64 ct.size = (tagRegion call).base := by
      rw [length, tagRegion, regionSlice, outputBuffer, BitVec.ofNat_add]
      exact BitVec.add_assoc _ _ _
    rw [pos, byteView_read]
    have targetSlot := regionSlice_valid _ (24 + call.plaintext.bytes.size) 16 call.outputAccess.valid extent
    have there := caller_region_contains_offset _ targetSlot i.val fits
    have noHeader : ¬(headerRegion call).Contains ((tagRegion call).base + BitVec.ofNat 64 i.val) := fun hit =>
      regionSlices_disjoint _ 8 16 (24 + call.plaintext.bytes.size) 16 call.outputAccess.valid (by omega) extent _ ⟨hit, there⟩
    rw [header_differs call hash.work room _ noHeader, getElem!_pos tagBytes i.val i.isLt]
    have byte := congrArg (fun b : EthLib.Cryptography.Aes.Block => b[i.val]) (tag_value call hash)
    simpa only [blockAt, Vector.getElem_ofFn, tagBytes, Vector.getElem_toArray, UInt8.toBitVec_ofBitVec]
      using congrArg UInt8.toBitVec byte
  dsimp only
  intro i
  have packed : gcmSeal call.key call.iv call.plaintext.bytes call.associated.bytes = ct ++ tagBytes := by
    apply ByteArray.ext
    simp only [gcmSeal, ByteArray.data_append, ct, tagBytes, tag, referenceCiphertext]
  have bound : i.val < (ct ++ tagBytes).size := by rw [← packed]; exact i.isLt
  have value := congrArg (fun data : ByteArray => data[i.val]!.toBitVec) packed
  have write := appended_bytes _ target ct tagBytes ciphertext authenticator ⟨i.val, bound⟩
  exact (by simpa only [target, BitVec.ofNat_add, BitVec.add_assoc] using write :
    (byteView (writeOutput s)).read8 (call.cpu.regs.get .r8 + BitVec.ofNat 64 (24 + i.val)) =
      (ct ++ tagBytes)[i.val]!.toBitVec).trans value.symm

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem encoded_output {base : Val} (call : Invocation base) {s : Cpu}
    (hash : HashState call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (capacity : (writeOutput s).readSize .q (call.cpu.regs.get .r8) = wrapperOutputCapacity call.cpu) :
    let out : ByteList := ⟨(wrapperOutputCapacity call.cpu).toNat, 24,
      gcmSeal call.key call.iv call.plaintext.bytes call.associated.bytes⟩
    EncodedByteList (byteView (writeOutput s)) (outputBuffer call.cpu call.outputExtent).base out := by
  dsimp only
  obtain ⟨offset, count⟩ := writeback_header_bytes call hash.work room
  refine ⟨?_, ?_, ?_, written_payload call hash room⟩
  · change (byteView (writeOutput s)).read64 (call.cpu.regs.get .r8) = _
    rw [← byteView_read64, capacity, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · exact (byteView_read64 _ _).symm.trans offset
  · exact (byteView_read64 _ _).symm.trans count

end Crypto.AES128GCMAE.X86_64
