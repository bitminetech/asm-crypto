import Proofs.AES128GCMAE.ARMEncodedFrame
import Proofs.AES128GCMAE.ARMTagValue

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (EncodedByteList appended_bytes regionSlice regionSlice_valid regionSlices_disjoint regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_word read64_eq_of_cells)
open Crypto.Reference (ByteList gcmRequired gcmTag gcmSeal aes128Expand)

def sealedValue {base : Addr} (call : Invocation base) : ByteList :=
  ⟨(entryCapacity call.cpu).toNat, 24, gcmSeal call.key call.iv call.plaintext.bytes call.associated.bytes⟩

def referenceTag {base : Addr} (call : Invocation base) : ByteArray :=
  ⟨(gcmTag (aes128Expand call.key) call.iv call.associated.bytes (referenceCiphertext call)).toArray⟩

private theorem tag_size {base : Addr} (call : Invocation base) : (referenceTag call).size = 16 :=
  Vector.size_toArray _

private theorem sealed_capacity {base : Addr} (call : Invocation base) {s : State}
    (hash : HashPrefix call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    (wroteHeader s).read64 (call.cpu.readReg64 .x4) = entryCapacity call.cpu := by
  change (wroteHeader s).read64 (call.cpu.readReg64 .x4) = call.cpu.mem.read64 (call.cpu.readReg64 .x4)
  apply read64_eq_of_cells
  intro i
  let allocation := outputBuffer call.cpu call.outputExtent
  let p := call.cpu.readReg64 .x4 + BitVec.ofNat 64 i.val
  let field := regionSlice allocation 0 8
  have fit := output_extent call room
  have valid : field.Valid := regionSlice_valid _ _ _ call.outputAccess.valid (by exact call.headers)
  have inField : field.Contains p := by
    have here := caller_region_contains_offset field valid i.val i.isLt
    simpa only [field, allocation, regionSlice, outputBuffer, BitVec.add_zero] using here
  have outContains : allocation.Contains p := regionSlice_inside _ _ _ call.outputAccess.valid call.headers _ inField
  have offStack : ¬(callStack call.cpu).Contains p := fun hit => call.stackOutput p ⟨hit, outContains⟩
  have apart : field.Disjoint (successWritten call) :=
    regionSlices_disjoint _ _ _ _ _ call.outputAccess.valid (by decide)
      (by change 8 + (32 + call.plaintext.bytes.size) ≤ call.outputExtent; omega)
  exact successful_memory_frame call hash room p offStack (fun hit => apart p ⟨inField, hit⟩)

private theorem length_fields {base : Addr} (call : Invocation base) {s : State}
    (hash : HashPrefix call s (authenticationValue call)) :
    (wroteHeader s).read64 (call.cpu.readReg64 .x4 + 8#64) = 24#64 ∧
      (wroteHeader s).read64 (call.cpu.readReg64 .x4 + 16#64) = BitVec.ofNat 64 (call.plaintext.bytes.size + 16) := by
  rw [header_stores, hash.work.output]
  have offset := writeWords_word (wroteTag s) (call.cpu.readReg64 .x4 + 8#64) (headerWord s) 2 0 (by decide) (by decide)
  have count := writeWords_word (wroteTag s) (call.cpu.readReg64 .x4 + 8#64) (headerWord s) 2 1 (by decide) (by decide)
  have word : entryCount call.cpu = BitVec.ofNat 64 call.plaintext.bytes.size := call.inputEncoding.count
  refine ⟨by simpa only [Nat.mul_zero, BitVec.add_zero, headerWord, if_true] using offset, ?_⟩
  simpa only [Nat.mul_one, BitVec.add_assoc, BitVec.reduceAdd, headerWord, Nat.one_ne_zero,
    if_false, hash.work.count, word, BitVec.ofNat_add] using count

private theorem header_disjoint_ciphertext {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    (headerFields call).Disjoint (ciphertextPayload call) := by
  have fit := output_extent call room
  exact regionSlices_disjoint _ _ _ _ _ call.outputAccess.valid (by decide)
    (by change 24 + call.plaintext.bytes.size ≤ call.outputExtent; omega)

private theorem header_disjoint_tag {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    (headerFields call).Disjoint (tagRegion call) :=
  regionSlices_disjoint _ _ _ _ _ call.outputAccess.valid (by change 8 + 16 ≤ 24 + call.plaintext.bytes.size; omega)
    (output_extent call room)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2900000 in
theorem output_encoded {base : Addr} (call : Invocation base) {s : State}
    (hash : HashPrefix call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    EncodedByteList (wroteHeader s) (call.cpu.readReg64 .x4) (sealedValue call) := by
  obtain ⟨offset, count⟩ := length_fields call hash
  let left := referenceCiphertext call
  let right := referenceTag call
  let result := call.cpu.readReg64 .x4 + 24#64
  have leftAddr : (ciphertextPayload call).base = result := rfl
  have length : left.size = call.plaintext.bytes.size := ciphertext_reference_size call
  have fitted : (sealedValue call).bytes.size = call.plaintext.bytes.size + 16 := Crypto.Reference.gcmSeal_size _ _ _ _
  have first (i : Fin left.size) : (wroteHeader s).read8 (result + BitVec.ofNat 64 i.val) = left[i.val]!.toBitVec := by
    let p := result + BitVec.ofNat 64 i.val
    have fit : i.val < (ciphertextPayload call).bytes := by
      change i.val < call.plaintext.bytes.size
      rw [← length]
      exact i.isLt
    have inside : (ciphertextPayload call).Contains p :=
      caller_region_contains_offset _ (ciphertext_payload_valid call room) _ fit
    have apart : ¬(headerFields call).Contains p := fun hit => header_disjoint_ciphertext call room p ⟨hit, inside⟩
    rw [read8_of_cell p ((header_keeps_payload call hash room p apart).trans (tag_keeps_ciphertext call hash room p inside)),
      getElem!_pos left i.val i.isLt]
    have ref := hash.ciphertext i.val i.isLt
    rwa [leftAddr] at ref
  have suffixAddress : result + BitVec.ofNat 64 left.size = (tagRegion call).base := by
    rw [length]
    simp only [result, tagRegion, regionSlice, outputBuffer, BitVec.ofNat_add, BitVec.add_assoc]
  have second (i : Fin right.size) :
      (wroteHeader s).read8 (result + BitVec.ofNat 64 left.size + BitVec.ofNat 64 i.val) = right[i.val]!.toBitVec := by
    let p := (tagRegion call).base + BitVec.ofNat 64 i.val
    have fits : i.val < 16 := by rw [← tag_size call]; exact i.isLt
    have valid : (tagRegion call).Valid := regionSlice_valid _ _ _ call.outputAccess.valid (output_extent call room)
    have inside : (tagRegion call).Contains p := caller_region_contains_offset _ valid _ fits
    have apart : ¬(headerFields call).Contains p := fun hit => header_disjoint_tag call room p ⟨hit, inside⟩
    rw [suffixAddress, read8_of_cell p (header_keeps_payload call hash room p apart), getElem!_pos right i.val i.isLt]
    have same := congrArg (fun b : Vector UInt8 16 => b[i.val]'fits) (written_tag call hash)
    dsimp only at same
    rw [blockAt, Vector.getElem_ofFn, tag_address call hash] at same
    exact (UInt8.toBitVec_ofBitVec _).symm.trans (congrArg UInt8.toBitVec same)
  refine ⟨?_, offset, ?_, ?_⟩
  · rw [sealed_capacity call hash room]
    simp only [sealedValue, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [fitted]
    exact count
  · intro i
    have split : (sealedValue call).bytes = left ++ right := by
      apply ByteArray.ext
      simp only [sealedValue, gcmSeal, ByteArray.data_append, left, right, referenceCiphertext, referenceTag]
    have bound : i.val < (left ++ right).size := by rw [← split]; exact i.isLt
    have same := congrArg (fun data : ByteArray => data[i.val]!.toBitVec) split
    have byte := appended_bytes (wroteHeader s) result left right first second ⟨i.val, bound⟩
    have read : (wroteHeader s).read8 (call.cpu.readReg64 .x4 + BitVec.ofNat 64 (24 + i.val)) =
        (left ++ right)[i.val]!.toBitVec := by
      simpa only [result, BitVec.ofNat_add, BitVec.add_assoc] using byte
    exact read.trans same.symm

end Crypto.AES128GCMAE.ARM64
