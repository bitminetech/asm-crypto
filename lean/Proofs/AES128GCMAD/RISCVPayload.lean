import Proofs.AES128GCMAD.RISCVBounds
import Proofs.AES128GCMAD.RISCVPathResources

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr)
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.AES128GCMAE.RISCV64 (wrapperOutputCapacity)
open Crypto.Reference (ByteList)

def ciphertextPayload {base : Addr} (call : Invocation base) : Region :=
  regionSlice (inputBuffer call.cpu call.inputExtent) call.sealed.offset (call.sealed.bytes.size - 16)

def aadPayload {base : Addr} (call : Invocation base) : Region :=
  regionSlice (aadBuffer call.cpu call.aadExtent) call.associated.offset call.associated.bytes.size

def plaintextPayload {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 24 (call.sealed.bytes.size - 16)

private theorem payload_fits (value : ByteList) (shape : value.WellFormed) (size : Nat) (fits : value.size ≤ size) :
    value.offset + value.bytes.size ≤ size := by
  obtain ⟨_, _, _, room⟩ := shape
  omega

theorem ciphertext_payload_geometry {base : Addr} (call : Invocation base) :
    (ciphertextPayload call).Valid ∧ ∀ p, (ciphertextPayload call).Contains p → (inputBuffer call.cpu call.inputExtent).Contains p := by
  have limit := payload_fits call.sealed call.inputLayout _ call.inputSize
  have fit : call.sealed.offset + (call.sealed.bytes.size - 16) ≤ call.inputExtent := by omega
  exact ⟨regionSlice_valid _ _ _ call.inputAccess.valid fit, regionSlice_inside _ _ _ call.inputAccess.valid fit⟩

theorem aad_payload_geometry {base : Addr} (call : Invocation base) :
    (aadPayload call).Valid ∧ ∀ p, (aadPayload call).Contains p → (aadBuffer call.cpu call.aadExtent).Contains p := by
  have fit := payload_fits call.associated call.aadLayout _ call.aadSize
  exact ⟨regionSlice_valid _ _ _ call.aadAccess.valid fit, regionSlice_inside _ _ _ call.aadAccess.valid fit⟩

theorem plaintext_payload_geometry {base : Addr} (call : Invocation base)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat) :
    (plaintextPayload call).Valid ∧ ∀ p, (plaintextPayload call).Contains p → (outputBuffer call.cpu call.outputExtent).Contains p := by
  have fit := room.trans call.capacity
  exact ⟨regionSlice_valid _ _ _ call.outputAccess.valid fit, regionSlice_inside _ _ _ call.outputAccess.valid fit⟩

theorem input_encoding_kept {base : Addr} (call : Invocation base) {s : Crypto.RISCV64.CPU} {prior : List (List Crypto.RISCV64.Access)}
    (start : NativePath call call.cpu prior s) : EncodedByteList s.mem (inputBuffer call.cpu call.inputExtent).base call.sealed := by
  apply call.inputEncoding.preserved call.inputLayout call.inputSize call.inputAccess.valid
  intro p hit
  have readonly : ((call.cpu.mem.perm p).w && !(call.cpu.mem.perm p).x) = false := by
    apply Bool.eq_false_iff.mpr
    intro writable
    exact call.separate p (call.permissions.write p writable) (.inr (.inr (.inl hit)))
  exact start.keeps_unwritable p readonly

theorem aad_encoding_kept {base : Addr} (call : Invocation base) {s : Crypto.RISCV64.CPU} {prior : List (List Crypto.RISCV64.Access)}
    (start : NativePath call call.cpu prior s) : EncodedByteList s.mem (aadBuffer call.cpu call.aadExtent).base call.associated := by
  apply call.aadEncoding.preserved call.aadLayout call.aadSize call.aadAccess.valid
  intro p hit
  have readonly : ((call.cpu.mem.perm p).w && !(call.cpu.mem.perm p).x) = false := by
    apply Bool.eq_false_iff.mpr
    intro writable
    exact call.separate p (call.permissions.write p writable) (.inr (.inr (.inr (.inl hit))))
  exact start.keeps_unwritable p readonly

end Crypto.AES128GCMAD.RISCV64
