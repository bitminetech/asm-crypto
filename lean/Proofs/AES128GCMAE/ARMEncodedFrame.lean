import Proofs.AES128GCMAE.ARMOutputFrame

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_word writeWords_outside writeWords)
open Crypto.Reference (gcmRequired)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2600000 in
theorem successful_memory_frame {base : Addr} (call : Invocation base) {s : State}
    (hash : HashPrefix call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat)
    (p : Addr) (offStack : ¬(callStack call.cpu).Contains p) (offWritten : ¬(successWritten call).Contains p) :
    (wroteHeader s).cells p = call.cpu.mem.cells p := by
  have offWork : ¬(workingStack call.cpu).Contains p := fun hit => offStack (working_inside_stack call p hit)
  have offCipher : ¬(ciphertextPayload call).Contains p := fun hit => offWritten (ciphertext_in_written call room p hit)
  have available : 96 ≤ call.cpu.sp.toNat := by have := call.stackAvailable; omega
  let saved := stackRegion call.cpu.sp 96
  have valid : saved.Valid := stackRegion_valid _ _ available
  have savedRange : saved = regionSlice (callStack call.cpu) 1440 96 := by
    rw [callStack, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl
  have offSaved : ¬saved.Contains p := fun hit => offStack
    (Crypto.HMACSHA256.regionSlice_inside _ _ _ call.stackAccess.valid (by change 1440 + 96 ≤ 1536; decide) p (savedRange ▸ hit))
  have same := writeWords_outside call.cpu.mem (call.cpu.sp - 96#64)
    (fun j => call.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister j)) 12 p
    (caller_outside_delta saved valid p offSaved)
  exact (writeback_frame call hash room p offWritten).trans ((hash.frame p offWork offCipher).trans same)

def headerFields {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8 16

def headerWord (s : State) (i : Nat) : Addr := if i = 0 then 24#64 else s.readReg64 .x24 + 16#64

theorem header_stores (s : State) : wroteHeader s = writeWords (wroteTag s) (s.readReg64 .x23 + 8#64) (headerWord s) 2 := by
  simp only [wroteHeader, writeWords, headerWord, Nat.reduceMul, BitVec.add_zero, if_true, Nat.one_ne_zero,
    if_false, BitVec.add_assoc, BitVec.reduceAdd]

theorem header_keeps_payload {base : Addr} (call : Invocation base) {s : State} (hash : HashPrefix call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) (p : Addr)
    (outside : ¬(headerFields call).Contains p) : (wroteHeader s).cells p = (wroteTag s).cells p := by
  rw [header_stores, hash.work.output]
  have span := output_extent call room
  have valid : (headerFields call).Valid := regionSlice_valid _ _ _ call.outputAccess.valid (by change 24 ≤ call.outputExtent; omega)
  exact writeWords_outside _ _ _ _ p (caller_outside_delta _ valid p outside)

private def nativeTagWord (s : State) (i : Nat) : Addr :=
  if i = 0 then s.mem.read64 (s.sp + 768#64) ^^^ s.mem.read64 (s.sp + 720#64)
  else s.mem.read64 (s.sp + 776#64) ^^^ s.mem.read64 (s.sp + 728#64)

private theorem tag_stores (s : State) : wroteTag s = writeWords s.mem (tagAddress s) (nativeTagWord s) 2 := by
  simp only [wroteTag, writeWords, nativeTagWord, Nat.reduceMul, BitVec.add_zero, if_true, Nat.one_ne_zero, if_false]

theorem tag_keeps_ciphertext {base : Addr} (call : Invocation base) {s : State} (hash : HashPrefix call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) (p : Addr)
    (inside : (ciphertextPayload call).Contains p) : (wroteTag s).cells p = s.mem.cells p := by
  rw [tag_stores, tag_address call hash]
  have span := output_extent call room
  have valid : (tagRegion call).Valid := regionSlice_valid _ _ _ call.outputAccess.valid
    (by change 24 + call.plaintext.bytes.size + 16 ≤ call.outputExtent; exact span)
  have disjoint : (ciphertextPayload call).Disjoint (tagRegion call) :=
    regionSlices_disjoint _ _ _ _ _ call.outputAccess.valid (by omega : 24 + call.plaintext.bytes.size ≤ _)
      (by change 24 + call.plaintext.bytes.size + 16 ≤ call.outputExtent; exact span)
  exact writeWords_outside _ _ _ _ p (caller_outside_delta _ valid p (fun hit => disjoint p ⟨inside, hit⟩))

end Crypto.AES128GCMAE.ARM64
