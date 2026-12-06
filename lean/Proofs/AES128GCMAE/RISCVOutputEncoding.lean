import Proofs.AES128GCMAE.RISCVTagValue

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256 (EncodedByteList appended_bytes regionSlice)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.Reference (ByteList gcmRequired gcmSeal gcmSeal_size gcmCiphertext_size gcmTag aes128Expand)

def sealedValue {base : Addr} (call : Invocation base) : ByteList :=
  ⟨(wrapperOutputCapacity call.cpu).toNat, 24, gcmSeal call.key call.iv call.plaintext.bytes call.associated.bytes⟩

private theorem output_metadata {base : Addr} (call : Invocation base) {s : CPU}
    (before : s.mem.read64 (call.cpu.reg 14#5) = wrapperOutputCapacity call.cpu) (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    (writeOutput call s).read64 (call.cpu.reg 14#5) = wrapperOutputCapacity call.cpu ∧
    (writeOutput call s).read64 (call.cpu.reg 14#5 + 8#64) = 24#64 ∧
    (writeOutput call s).read64 (call.cpu.reg 14#5 + 16#64) = BitVec.ofNat 64 (call.plaintext.bytes.size + 16) := by
  have fit := room.trans call.capacity
  unfold gcmRequired at fit
  have cap : (writeOutput call s).read64 (call.cpu.reg 14#5 + BitVec.ofNat 64 0) =
      s.mem.read64 (call.cpu.reg 14#5 + BitVec.ofNat 64 0) := by
    apply output_read64_preserved call _ _ 0 (by omega)
    intro p here
    apply write_output_frame call s room p
    intro hit
    change (regionSlice (outputBuffer call.cpu call.outputExtent) 8
      (if (wrapperOutputCapacity call.cpu).toNat < gcmRequired call.plaintext then 0 else 32 + call.plaintext.bytes.size)).Contains p at hit
    rw [if_neg (Nat.not_lt.mpr room)] at hit
    exact output_word_disjoint call 0 8 8 (32 + call.plaintext.bytes.size) (by omega) (by omega) (.inl (by decide)) p ⟨here, hit⟩
  have offWord : (writeOutput call s).read64 (call.cpu.reg 14#5 + 8#64) = 24#64 := by
    let m := (writeTag call s).write64 (call.cpu.reg 14#5 + 8#64) 24
    have fixed : (writeOutput call s).read64 (call.cpu.reg 14#5 + BitVec.ofNat 64 8) =
        m.read64 (call.cpu.reg 14#5 + BitVec.ofNat 64 8) := by
      apply output_read64_preserved call _ _ 8 (by omega)
      intro p here
      exact output_word_frame call 16 (by omega) m _ p
        (fun hit => output_word_disjoint call 8 8 16 8 (by omega) (by omega) (.inl (by decide)) p ⟨here, hit⟩)
    exact fixed.trans (read_written_word _ _ _)
  refine ⟨?_, offWord, read_written_word _ _ _⟩
  change (writeOutput call s).read64 (call.cpu.reg 14#5 + 0#64) = s.mem.read64 (call.cpu.reg 14#5 + 0#64) at cap
  rw [BitVec.add_zero] at cap
  exact cap.trans before

private theorem header_keeps_payload {base : Addr} (call : Invocation base) (s : CPU)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) (off len : Nat)
    (floor : 24 ≤ off) (fit : off + len ≤ call.outputExtent) (p : Addr) (inPayload : (outputSlot call off len).Contains p) :
    (writeOutput call s).cells p = (writeTag call s).cells p := by
  have total := room.trans call.capacity
  unfold gcmRequired at total
  have away (k : Nat) (limit : k + 8 ≤ 24) : ¬(outputSlot call k 8).Contains p :=
    fun hit => output_word_disjoint call k 8 off len (by omega) fit (.inl (by omega)) p ⟨hit, inPayload⟩
  exact (output_word_frame call 16 (by omega) _ _ p (away 16 (by decide))).trans
    (output_word_frame call 8 (by omega) _ _ p (away 8 (by decide)))

theorem write_tag_block {base : Addr} (call : Invocation base) (s : CPU)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    blockAt (writeOutput call s) (tagRegion call).base = blockAt (writeTag call s) (tagRegion call).base := by
  have size := room.trans call.capacity
  unfold gcmRequired at size
  apply block_at_congr
  intro i
  exact header_keeps_payload call s room (24 + call.plaintext.bytes.size) 16 (by omega) size _
    (output_slot_cell call _ 16 i.val size i.isLt)

theorem write_ciphertext_byte {base : Addr} (call : Invocation base) {s : CPU} (state : HashState call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) (i : Fin call.plaintext.bytes.size) :
    (writeOutput call s).read8 ((ciphertextPayload call).base + BitVec.ofNat 64 i.val) =
      (referenceCiphertext call)[i.val]!.toBitVec := by
  let p := (ciphertextPayload call).base + BitVec.ofNat 64 i.val
  have size := room.trans call.capacity
  unfold gcmRequired at size
  have fit : 24 + call.plaintext.bytes.size ≤ call.outputExtent := by omega
  have inside : (outputSlot call 24 call.plaintext.bytes.size).Contains p :=
    output_slot_cell call 24 call.plaintext.bytes.size i.val fit i.isLt
  have framing := header_keeps_payload call s room 24 call.plaintext.bytes.size (by decide) fit p inside
  have untouched := write_tag_frame call s room p (fun hit =>
    output_word_disjoint call 24 call.plaintext.bytes.size (24 + call.plaintext.bytes.size) 16 fit size (.inl (Nat.le_refl _))
      p ⟨inside, hit⟩)
  exact (read8_of_cell p (framing.trans untouched)).trans (state.bytes i)

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3500000 in
theorem sealed_encoding {base : Addr} (call : Invocation base) {s : CPU} (state : HashState call s (authenticationValue call))
    (capacity : s.mem.read64 (call.cpu.reg 14#5) = wrapperOutputCapacity call.cpu)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    EncodedByteList (writeOutput call s) (outputBuffer call.cpu call.outputExtent).base (sealedValue call) := by
  have fields := output_metadata call capacity room
  have tag := (write_tag_block call s room).trans (tag_value call state)
  have ciphertextSize : (referenceCiphertext call).size = call.plaintext.bytes.size := gcmCiphertext_size _ _ _
  have valueSize : (sealedValue call).bytes.size = call.plaintext.bytes.size + 16 := gcmSeal_size _ _ _ _
  refine ⟨?_, fields.2.1, ?_, ?_⟩
  · rw [show (outputBuffer call.cpu call.outputExtent).base = call.cpu.reg 14#5 from rfl, fields.1]
    change wrapperOutputCapacity call.cpu = BitVec.ofNat 64 (wrapperOutputCapacity call.cpu).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [valueSize]
    exact fields.2.2
  · intro i
    let base := (outputBuffer call.cpu call.outputExtent).base
    let cipher := referenceCiphertext call
    let expectedTag := gcmTag (aes128Expand call.key) call.iv call.associated.bytes cipher
    let suffix : ByteArray := ⟨expectedTag.toArray⟩
    have concat : (sealedValue call).bytes = cipher ++ suffix := by
      apply ByteArray.ext
      simp only [sealedValue, gcmSeal, cipher, suffix, expectedTag, referenceCiphertext, ByteArray.data_append]
    have inBytes : i.val < (cipher ++ suffix).size := Nat.lt_of_lt_of_eq i.isLt (congrArg ByteArray.size concat)
    have left (j : Fin cipher.size) :
        (writeOutput call s).read8 (base + 24#64 + BitVec.ofNat 64 j.val) = cipher[j.val]!.toBitVec := by
      let inputIndex : Fin call.plaintext.bytes.size := Fin.cast ciphertextSize j
      exact write_ciphertext_byte call state room inputIndex
    have tailSize : suffix.size = 16 := by simp only [suffix, ByteArray.size, Vector.size_toArray]
    have tagBase : (tagRegion call).base = base + 24#64 + BitVec.ofNat 64 cipher.size := by
      have len : cipher.size = call.plaintext.bytes.size := ciphertextSize
      rw [len]
      simp only [base, tagRegion, regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
    have right (j : Fin suffix.size) :
        (writeOutput call s).read8 (base + 24#64 + BitVec.ofNat 64 cipher.size + BitVec.ofNat 64 j.val) =
          suffix[j.val]!.toBitVec := by
      let tagIndex : Fin 16 := Fin.cast tailSize j
      have byte := congrArg (fun v : EthLib.Cryptography.Aes.Block => v[tagIndex.val].toBitVec) tag
      simp only [blockAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec] at byte
      rw [getElem!_pos suffix j.val j.isLt]
      simpa only [tagBase] using byte
    have byte := appended_bytes (writeOutput call s) (base + 24#64) cipher suffix left right ⟨i.val, inBytes⟩
    have byteAt : (sealedValue call).bytes[i.val]!.toBitVec = (cipher ++ suffix)[i.val]!.toBitVec :=
      congrArg (fun value : ByteArray => value[i.val]!.toBitVec) concat
    have actual : (writeOutput call s).read8 (base + BitVec.ofNat 64 (24 + i.val)) =
        (cipher ++ suffix)[i.val]!.toBitVec := by
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using byte
    exact actual.trans byteAt.symm

end Crypto.AES128GCMAE.RISCV64
