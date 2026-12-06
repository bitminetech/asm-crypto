import Proofs.AES128GCMAD.X86WritePlaintext
import Proofs.AES128GCMAE.X86HashCompose

namespace Crypto.AES128GCMAD.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_subset regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.X86_64 (Event byteView byteView_read byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (ctrXorEvents executeCtrXor CtrXorSchedule)
open Crypto.AES128GCMAE.X86_64 (wrapperPC wrapperStack wrapperOutputCapacity outputBuffer callStack)
open Crypto.Reference (ByteList aes128Expand gcmCiphertext gcmCiphertext_size gcmEncryptedPayload gcmEncryptedPayload_size)

def decryptedBytes {base : Val} (call : Invocation base) : ByteArray :=
  gcmCiphertext (aes128Expand call.key) call.iv (gcmEncryptedPayload call.sealed.bytes)

theorem decrypted_size {base : Val} (call : Invocation base) : (decryptedBytes call).size = call.sealed.bytes.size - 16 := by
  simp only [decryptedBytes, gcmCiphertext_size, gcmEncryptedPayload_size]

def plaintextValue {base : Val} (call : Invocation base) : ByteList :=
  ⟨(wrapperOutputCapacity call.cpu).toNat, 24, decryptedBytes call⟩

def successWritten {base : Val} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8 (16 + (call.sealed.bytes.size - 16))

theorem written_inside_output {base : Val} (call : Invocation base)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∀ p, (successWritten call).Contains p → (outputBuffer call.cpu call.outputExtent).Contains p := by
  have fit := room.trans call.capacity
  exact regionSlice_inside _ _ _ call.outputAccess.valid (by change 8 + (16 + (call.sealed.bytes.size - 16)) ≤ call.outputExtent; omega)

theorem header_inside_written {base : Val} (call : Invocation base)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∀ p, (outputHeaderRegion call).Contains p → (successWritten call).Contains p := by
  have fit := room.trans call.capacity
  exact regionSlice_subset _ _ _ _ _ call.outputAccess.valid (by decide)
    (by omega)
    (by change 8 + (16 + (call.sealed.bytes.size - 16)) ≤ call.outputExtent; omega)

theorem plaintext_inside_written {base : Val} (call : Invocation base)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∀ p, (plaintextPayload call).Contains p → (successWritten call).Contains p := by
  have fit := room.trans call.capacity
  exact regionSlice_subset _ _ _ _ _ call.outputAccess.valid (by decide)
    (by omega)
    (by change 8 + (16 + (call.sealed.bytes.size - 16)) ≤ call.outputExtent; omega)

structure DecipherTrace {base : Val} (call : Invocation base) (events : List Event) : Prop where
  body : ∃ (child : Cpu) (prior : List Event), LinkedReplay (family base) call.authority call.cpu prior child ∧
    PlacedDecipher call child ∧ CtrXorSchedule child (aes128Expand call.key) ∧
    events = decipherSetupEvents base (wrapperStack call.cpu) ++ ctrXorEvents child .low32

set_option maxRecDepth 11500 in
theorem native_plaintext {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (tag : AfterTag call s)
    (ok : matched call) (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out entry events, LinkedReplay (family base) call.authority s events out ∧ DecipherResult call entry out ∧
      (∀ p, ¬(workingRegion call.cpu).Contains p → ¬(plaintextPayload call).Contains p →
        out.mem.read p = (pushedMemory call.cpu 6).read p) ∧
      events.length ≤ 7 + ctrBudget (call.sealed.bytes.size - 16) ∧ DecipherTrace call events := by
  let entry := step CallSite.decipher.instruction (execute decipherArgs s)
  obtain ⟨prepare, placed, memory⟩ := place_decipher call start tag ok
  have path := start.append prepare
  obtain ⟨keys, counter⟩ := decipher_material call tag placed memory
  obtain ⟨native, bound, result⟩ := decipher_ciphertext call path placed room keys counter
  refine ⟨executeCtrXor entry .low32, entry, _, prepare.append native, result, ?_, ?_, ⟨entry, _, path, placed, keys, rfl⟩⟩
  · intro p offStack offOutput
    have noCtr : ¬(Crypto.AES128CTR.X86_64.ctrStackAllocation entry).Contains p := by
      rw [decipher_stack call placed]
      exact outside_work call p offStack 112 552 (by decide)
    rw [result.frame p noCtr offOutput, memory]
    exact (link_frame call _ _ p (outside_work call p offStack 656 8 (by decide))).trans (tag.state.frame p offStack)
  · have prefixLength : (decipherSetupEvents base (wrapperStack call.cpu)).length = 7 := by
      rw [decipherSetupEvents, List.length_append, List.length_singleton, Crypto.AES128GCMAE.X86_64.static_length]
      decide +kernel
    rw [List.length_append, prefixLength]
    exact Nat.add_le_add_left bound _

set_option maxRecDepth 10000 in
theorem encoded_plaintext {base : Val} (call : Invocation base) {inCtr s out : Cpu}
    (run : DecipherResult call inCtr s) (header : PlaintextHeader call s out)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat)
    (capacity : out.mem.readSize .q (call.cpu.regs.get .r8) = wrapperOutputCapacity call.cpu) :
    Crypto.HMACSHA256.EncodedByteList (byteView out.mem) (outputBuffer call.cpu call.outputExtent).base (plaintextValue call) := by
  have extent := room.trans call.capacity
  have headerFits : 24 ≤ call.outputExtent := by omega
  obtain ⟨offset, count⟩ := plaintext_headers call run.work headerFits
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (byteView out.mem).read64 (call.cpu.regs.get .r8) = _
    rw [← byteView_read64, capacity, plaintextValue, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · change (byteView out.mem).read64 (call.cpu.regs.get .r8 + 8#64) = 24#64
    rw [← byteView_read64, header.memory]
    exact offset
  · change (byteView out.mem).read64 (call.cpu.regs.get .r8 + 16#64) = BitVec.ofNat 64 (decryptedBytes call).size
    rw [← byteView_read64, header.memory, count, decrypted_size]
  · intro i
    have fits : i.val < call.sealed.bytes.size - 16 := by simpa only [plaintextValue, decrypted_size] using i.isLt
    let p := call.cpu.regs.get .r8 + BitVec.ofNat 64 (24 + i.val)
    have pos : p = atByte (plaintextPayload call).base i.val := by
      simp only [p, atByte, plaintextPayload, regionSlice, outputBuffer, BitVec.ofNat_add, BitVec.add_assoc]
    have there : (plaintextPayload call).Contains p := by
      rw [pos]
      exact caller_region_contains_offset _ (plaintext_payload_geometry call room).1 i.val fits
    have offHeader : ¬(outputHeaderRegion call).Contains p := fun hit =>
      regionSlices_disjoint _ 8 16 24 (call.sealed.bytes.size - 16) call.outputAccess.valid (by decide) extent p ⟨hit, there⟩
    change (byteView out.mem).read8 p = (decryptedBytes call)[i.val]!.toBitVec
    rw [byteView_read, header.memory, header_leaves_payload call run.work headerFits p offHeader, pos,
      getElem!_pos _ _ (by simpa only [decrypted_size] using fits)]
    exact run.bytes i.val fits

end Crypto.AES128GCMAD.X86_64
