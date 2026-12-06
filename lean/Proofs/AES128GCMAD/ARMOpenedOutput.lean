import Proofs.AES128GCMAD.ARMOpenedHeader

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlices_disjoint regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.AES128GCMAE.ARM64 (Addr entryCapacity outputBuffer callStack workingStack)
open Crypto.Reference (ByteList aes128Expand gcmCiphertext gcmCiphertext_size gcmEncryptedPayload gcmEncryptedPayload_size)

def openedValue {base : Addr} (call : Invocation base) : ByteList :=
  ⟨(entryCapacity call.cpu).toNat, 24, gcmCiphertext (aes128Expand call.key) call.iv (gcmEncryptedPayload call.sealed.bytes)⟩

theorem opened_size {base : Addr} (call : Invocation base) : (openedValue call).bytes.size = payloadCount call := by
  simp only [openedValue, gcmCiphertext_size, gcmEncryptedPayload_size]

theorem opened_memory_frame {base : Addr} (call : Invocation base) {s : State} (decrypted : Deciphered call s)
    (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) (p : Addr)
    (offStack : ¬(callStack call.cpu).Contains p) (offWritten : ¬(openedWritten call).Contains p) :
    (openedHeader s).cells p = call.cpu.mem.cells p :=
  (header_frame call decrypted room p (fun hit => offWritten (fields_inside_written call room p hit))).trans
    ((decrypted.frame p (fun hit => offStack (working_inside_stack call p hit))
      (fun hit => offWritten (payload_inside_written call room p hit))).trans (frame_keeps_outside_stack call p offStack))

private theorem opened_capacity {base : Addr} (call : Invocation base) {s : State} (decrypted : Deciphered call s)
    (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) :
    (openedHeader s).read64 (call.cpu.readReg64 .x4) = entryCapacity call.cpu := by
  change (openedHeader s).read64 (call.cpu.readReg64 .x4) = call.cpu.mem.read64 (call.cpu.readReg64 .x4)
  apply read64_eq_of_cells
  intro i
  let allocation := outputBuffer call.cpu call.outputExtent
  let p := call.cpu.readReg64 .x4 + BitVec.ofNat 64 i.val
  let field := regionSlice allocation 0 8
  have fit := output_room call room
  have valid : field.Valid := regionSlice_valid _ _ _ call.outputAccess.valid call.headers
  have inField : field.Contains p := by
    have here := caller_region_contains_offset field valid i.val i.isLt
    simpa only [field, allocation, regionSlice, outputBuffer, BitVec.add_zero] using here
  have inBuffer : allocation.Contains p := regionSlice_inside _ _ _ call.outputAccess.valid call.headers _ inField
  have apart : field.Disjoint (openedWritten call) := regionSlices_disjoint _ _ _ _ _ call.outputAccess.valid (by decide)
    (by change 8 + (16 + payloadCount call) ≤ call.outputExtent; omega)
  exact opened_memory_frame call decrypted room p (fun hit => call.stackOutput p ⟨hit, inBuffer⟩)
    (fun hit => apart p ⟨inField, hit⟩)

theorem opened_output_encoded {base : Addr} (call : Invocation base) {s : State} (decrypted : Deciphered call s)
    (room : 24 + payloadCount call ≤ (entryCapacity call.cpu).toNat) :
    EncodedByteList (openedHeader s) (outputBuffer call.cpu call.outputExtent).base (openedValue call) := by
  have fields : openedHeader s = Crypto.HMACSHA256.ARM64.writeWords s.mem
      (call.cpu.readReg64 .x4 + 8#64) (openedHeaderWord s) 2 := by
    rw [opened_header_stores, decrypted.work.output]
  have offset := writeWords_word s.mem (call.cpu.readReg64 .x4 + 8#64) (openedHeaderWord s) 2 0 (by decide) (by decide)
  have count := writeWords_word s.mem (call.cpu.readReg64 .x4 + 8#64) (openedHeaderWord s) 2 1 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (openedHeader s).read64 (call.cpu.readReg64 .x4) = _
    rw [opened_capacity call decrypted room]
    simp only [openedValue, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [fields]
    simpa only [openedValue, openedHeaderWord, outputBuffer, Nat.mul_zero, BitVec.add_zero, if_true] using offset
  · rw [fields, opened_size]
    have countValue : s.readReg64 .x24 = BitVec.ofNat 64 (payloadCount call) := by
      simpa using congrArg (BitVec.ofNat 64) decrypted.work.count
    simpa only [openedHeaderWord, outputBuffer, Nat.mul_one, BitVec.add_assoc, BitVec.reduceAdd,
      Nat.one_ne_zero, if_false, countValue] using count
  · intro i
    let addr := (openedPayload call).base + BitVec.ofNat 64 i.val
    have fit : i.val < payloadCount call := by rw [← opened_size call]; exact i.isLt
    have regionValid : (openedPayload call).Valid := regionSlice_valid _ _ _ call.outputAccess.valid (output_room call room)
    have inside : (openedPayload call).Contains addr := caller_region_contains_offset _ regionValid _ fit
    have disjoint : (openedFields call).Disjoint (openedPayload call) :=
      regionSlices_disjoint _ _ _ _ _ call.outputAccess.valid (by decide) (output_room call room)
    have unchanged := read8_of_cell addr (header_frame call decrypted room addr (fun hit => disjoint addr ⟨hit, inside⟩))
    have output := decrypted.bytes i.val fit
    rw [getElem!_pos (openedValue call).bytes i.val i.isLt]
    simpa only [openedValue, openedPayload, regionSlice, addr, atByte, BitVec.ofNat_add, BitVec.add_assoc] using unchanged.trans output

end Crypto.AES128GCMAD.ARM64
