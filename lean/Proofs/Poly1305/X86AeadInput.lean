import Proofs.Poly1305.X86AeadEffects
import Proofs.Poly1305.X86AeadInit

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Reference (ByteList)

theorem AeadReplay.input_cells {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s) (r : Region)
    (member : r ∈ aeadInputs call.cpu call.text call.aad) (p : Word) (inside : r.Contains p) :
    (byteView s.mem).cells p = (byteView call.cpu.mem).cells p := by
  have readonly : ¬call.authority.writable p := by
    intro write
    rcases call.scopeRights.write p write with stack | output
    · exact call.stackInputs _ member _ ⟨stack, inside⟩
    · exact call.outputInputs _ member _ ⟨output, inside⟩
  exact congrArg (fun x => some (none, x)) (prior.keeps_unwritable p readonly)

theorem AeadReplay.text_encoding {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s) :
    EncodedByteList (byteView s.mem) (aeadText call.cpu call.text).base call.text :=
  call.textEncoding.preserved call.textLayout (Nat.le_refl _) (call.extent (aeadText call.cpu call.text) (by simp [aeadInputs]))
    (prior.input_cells call (aeadText call.cpu call.text) (by simp [aeadInputs]))

theorem AeadReplay.aad_encoding {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s) :
    EncodedByteList (byteView s.mem) (aeadAad call.cpu call.aad).base call.aad :=
  call.aadEncoding.preserved call.aadLayout (Nat.le_refl _) (call.extent (aeadAad call.cpu call.aad) (by simp [aeadInputs]))
    (prior.input_cells call (aeadAad call.cpu call.aad) (by simp [aeadInputs]))

theorem AeadInvocation.header_read {base mode} (call : AeadInvocation base mode) (r : Region)
    (member : r ∈ aeadReads call.cpu call.text call.aad) (valid : r.Valid)
    (off : Nat) (fits : off + 8 ≤ r.bytes) (i : Nat) (hi : i < 8) :
    Readable call.authority (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact call.inputRead r member _ (caller_region_contains_offset r valid (off + i) (by omega))

theorem AeadInvocation.text_header {base mode} (call : AeadInvocation base mode) :
    (aeadHeader (aeadText call.cpu call.text).base).Valid := by
  have extent := call.extent (aeadText call.cpu call.text) (by simp [aeadInputs])
  change (aeadText call.cpu call.text).base.toNat + call.text.size ≤ 2 ^ 64 at extent
  change (aeadText call.cpu call.text).base.toNat + 24 ≤ 2 ^ 64
  obtain ⟨a, _, b, _⟩ := call.textLayout
  omega

theorem AeadInvocation.aad_header {base mode} (call : AeadInvocation base mode) :
    (aeadHeader (aeadAad call.cpu call.aad).base).Valid := by
  have extent := call.extent (aeadAad call.cpu call.aad) (by simp [aeadInputs])
  change (aeadAad call.cpu call.aad).base.toNat + call.aad.size ≤ 2 ^ 64 at extent
  change (aeadAad call.cpu call.aad).base.toNat + 24 ≤ 2 ^ 64
  obtain ⟨a, _, b, _⟩ := call.aadLayout
  omega

theorem AeadInvocation.aad_count_fits {base mode} (call : AeadInvocation base mode) : call.aad.bytes.size < 2 ^ 64 := by
  have extent := call.extent (aeadAad call.cpu call.aad) (by simp [aeadInputs])
  change (aeadAad call.cpu call.aad).base.toNat + call.aad.size ≤ 2 ^ 64 at extent
  obtain ⟨_, _, _, _⟩ := call.aadLayout
  omega

theorem AeadReplay.seal_source {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s)
    (text : s.regs.get .r12 = (aeadText call.cpu call.text).base) :
    cipherSource .seal s = (aeadPayload (aeadText call.cpu call.text).base call.text).base := by
  rw [cipherSource, text, byteView_read64, (prior.text_encoding call).offset, aeadPayload, BitVec.add_comm]

theorem AeadReplay.aad_source {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.authority call.cpu first s)
    (aad : s.regs.get .r13 = (aeadAad call.cpu call.aad).base) :
    aadSource s = (aeadPayload (aeadAad call.cpu call.aad).base call.aad).base ∧
      aadCount s = BitVec.ofNat 64 call.aad.bytes.size := by
  constructor
  · rw [aadSource, aad, byteView_read64, (prior.aad_encoding call).offset, aeadPayload, BitVec.add_comm]
  · rw [aadCount, aad, byteView_read64, (prior.aad_encoding call).count]

end Crypto.Poly1305.X86_64
