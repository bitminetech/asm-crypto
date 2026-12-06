import Proofs.AES128GCMAE.X86HashPhase
import Proofs.AES128GCMAE.X86EncryptPrefix
import Proofs.AES128GCMAE.X86LengthSetup

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event byteView_read)
open Crypto.X86_64.Linked (LinkedReplay)
open AES128GHASH (ethUpdate)
open AES128GHASH.X86_64 (inputRegion message message_size message_byte bytesAt)
open Crypto.Reference (gcmBlockValue gcmRequired gcmCiphertext gcmCiphertext_size aes128Expand)

theorem message_equals (m : Mem) (ptr : Val) (len : Nat) (data : ByteArray) (sameSize : len = data.size)
    (encoded : ∀ i (inside : i < data.size), m.read (ptr + BitVec.ofNat 64 i) = data[i].toBitVec) :
    message m ptr len = data := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.size_data, message_size, sameSize]
  · intro i l r
    change (message m ptr len)[i]'l = data[i]'r
    rw [message_byte, bytesAt, encoded i r]

theorem aad_message {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) :
    message s.mem (aadPayload call).base (aadPayload call).bytes = call.associated.bytes := by
  apply message_equals _ _ _ _ rfl
  intro i fits
  have orig := (aad_encoding_kept call start).bytes ⟨i, fits⟩
  simpa only [aadPayload, regionSlice, aadBuffer, BitVec.ofNat_add, BitVec.add_assoc, byteView_read, getElem!_pos call.associated.bytes i fits] using orig

theorem ciphertext_message {base : Val} (call : Invocation base) {s : Cpu}
    (payload : ∀ i (fits : i < call.plaintext.bytes.size),
      s.mem.read ((ciphertextPayload call).base + BitVec.ofNat 64 i) =
        ((gcmCiphertext (aes128Expand call.key) call.iv call.plaintext.bytes)[i]'(by rwa [gcmCiphertext_size])).toBitVec) :
    message s.mem (ciphertextPayload call).base (ciphertextPayload call).bytes =
      gcmCiphertext (aes128Expand call.key) call.iv call.plaintext.bytes := by
  apply message_equals _ _ _ _ (gcmCiphertext_size _ _ _).symm
  intro i inside
  rw [gcmCiphertext_size] at inside
  exact payload i inside

theorem HashPhaseResult.keeps_output {base : Val} {site : HashSite} {call : Invocation base} {s out : Cpu}
    (phase : HashPhaseResult site call s out) (p : Val) (hit : (outputBuffer call.cpu call.outputExtent).Contains p) :
    out.mem.read p = s.mem.read p :=
  phase.frame p
    (fun y => call.stackOutput _ ⟨(stack_slot call 1432 16 (by decide)).2 _ y, hit⟩)
    (fun frame => call.stackOutput _ ⟨(stack_slot call 584 80 (by decide)).2 _ frame, hit⟩)

theorem HashPhaseResult.keeps_block {base : Val} {site : HashSite} {call : Invocation base} {s out : Cpu}
    (phase : HashPhaseResult site call s out) (off : Nat) (before : off + 16 ≤ 768) :
    blockAt out.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply block_at_congr
  intro i fit
  have p := caller_region_contains_offset _ (workspace_region call off 16 (by omega)).1 i fit
  change (workSlot (wrapperStack call.cpu) off 16).Contains _ at p
  rw [workspace_slot_eq] at p
  apply phase.frame
  · exact fun hit => regionSlices_disjoint _ _ 16 1432 16 call.stackAccess.valid (by omega)
      (by change 1432 + 16 ≤ 1536; decide) _ ⟨p, hit⟩
  · exact fun hit => regionSlices_disjoint _ 584 80 _ 16 call.stackAccess.valid (by omega)
      (by change 664 + off + 16 ≤ 1536; omega) _ ⟨hit, p⟩

theorem aad_link {base : Val} (call : Invocation base) :
    (regionSlice (callStack call.cpu) 656 8).Disjoint (aadPayload call) := by
  intro p both
  exact call.separate p (.inl ((stack_slot call 656 8 (by decide)).2 _ both.1))
    (.inr (.inr (.inr (.inl ((aad_payload_geometry call).2 _ both.2)))))

theorem ciphertext_link {base : Val} (call : Invocation base) (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    (regionSlice (callStack call.cpu) 656 8).Disjoint (ciphertextPayload call) := by
  intro p both
  exact call.stackOutput p ⟨(stack_slot call 656 8 (by decide)).2 _ both.1,
    (ciphertext_payload_geometry call room).2 _ both.2⟩

theorem lengths_link {base : Val} (call : Invocation base) :
    (regionSlice (callStack call.cpu) 656 8).Disjoint (lengthRegion call.cpu) :=
  regionSlices_disjoint _ 656 8 1448 16 call.stackAccess.valid (by decide) (by change 1448 + 16 ≤ 1536; decide)

end Crypto.AES128GCMAE.X86_64
