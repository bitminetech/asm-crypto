import Proofs.AES128GCMAE.RISCVEncryptPrefix
import Proofs.AES128GCMAE.RISCVHashRun

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.Reference (gcmBlockValue gcmCiphertext gcmCiphertext_size gcmJ0 gcmLengths gcmRequired aes128Expand)
open EthLib.Cryptography.Aes (Block cipher)
open EthLib.Base.ByteOrder (toBE)
open AES128GHASH.RV64 (fullWords message message_size message_byte)

theorem message_equals (m : Arm64.Memory) (p : Addr) (len : Nat) (data : ByteArray) (sameSize : len = data.size)
    (bytes : ∀ i (fits : i < data.size), m.read8 (p + BitVec.ofNat 64 i) = data[i].toBitVec) :
    message m p len = data := by
  apply ByteArray.ext
  apply Array.ext
  · simp only [ByteArray.size_data, message_size, sameSize]
  · intro i l r
    change (message m p len)[i]'l = data[i]'r
    rw [message_byte, bytes i r]

theorem block_message (m : Arm64.Memory) (p : Addr) : message m p 16 = ⟨(blockAt m p).toArray⟩ := by
  apply message_equals m p 16 _ (by simp)
  intro i fits
  simp only [ByteArray.getElem_eq_getElem_data, Vector.getElem_toArray, blockAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]

theorem padded_block (value : Block) : AES128GHASH.ethPaddedBlock ⟨value.toArray⟩ 0 = gcmBlockValue value := by
  unfold AES128GHASH.ethPaddedBlock gcmBlockValue
  congr 2
  apply List.ext_getElem
  · simp [AES128GHASH.paddedBytes]
  · intro i left right
    have fit : i < 16 := by simpa using right
    simp only [AES128GHASH.paddedBytes, List.getElem_map, List.getElem_range, Nat.zero_add]
    rw [getElem?_pos (⟨value.toArray⟩ : ByteArray) i (by simpa using fit), Option.getD_some]
    rfl

theorem full_words_value (m : Arm64.Memory) (p : Addr) : (fullWords m p).pack = gcmBlockValue (blockAt m p) := by
  have h := AES128GHASH.RV64.read_full_block m p 16 0 (by decide)
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h
  rw [block_message] at h
  exact h.trans (padded_block _)

def referenceCiphertext {base : Addr} (call : Invocation base) :=
  gcmCiphertext (aes128Expand call.key) call.iv call.plaintext.bytes

def hashKey {base : Addr} (call : Invocation base) := gcmBlockValue (cipher 10 (aes128Expand call.key) (toBE 16 0))

def aadValue {base : Addr} (call : Invocation base) := AES128GHASH.ethUpdate 0 (hashKey call) call.associated.bytes
def ciphertextValue {base : Addr} (call : Invocation base) := AES128GHASH.ethUpdate (aadValue call) (hashKey call) (referenceCiphertext call)
def authenticationValue {base : Addr} (call : Invocation base) :=
  AES128GHASH.mul (ciphertextValue call ^^^ gcmBlockValue (gcmLengths call.associated.bytes.size call.plaintext.bytes.size))
    (hashKey call)

theorem aad_message {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) :
    message s.mem (aadPayload call).base (aadPayload call).bytes = call.associated.bytes := by
  apply message_equals _ _ _ _ rfl
  intro i fit
  have read := (path.aad_encoding call).bytes ⟨i, fit⟩
  rw [getElem!_pos call.associated.bytes i fit] at read
  simpa only [aadPayload, Crypto.HMACSHA256.regionSlice, aadBuffer, BitVec.ofNat_add, BitVec.add_assoc] using read

theorem HashResult.keeps_output {base : Addr} {call : Invocation base} {src : Region} {resume : Nat} {s out : CPU}
    (result : HashResult call src resume s out) (p : Addr) (inside : (outputBuffer call.cpu call.outputExtent).Contains p) :
    out.mem.cells p = s.mem.cells p :=
  result.frame p (fun h => call.stackOutput p ⟨(stack_slot call 640 32 (by decide)).2 p h, inside⟩)
    (fun h => call.stackOutput p ⟨(work_slot_geometry call 768 16 (by decide)).2 p h, inside⟩)

theorem HashResult.keeps_block {base : Addr} {call : Invocation base} {src : Region} {resume : Nat} {s out : CPU}
    (result : HashResult call src resume s out) (off : Nat) (before : off + 16 ≤ 768) :
    blockAt out.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply block_at_congr
  intro i
  have inside := workspace_offset call off 16 i.val (by omega) i.isLt
  apply result.frame
  · rw [hashStack]
    rw [work_slot_position] at inside
    exact fun frame => Crypto.HMACSHA256.regionSlices_disjoint _ 640 32 (672 + off) 16 call.stackAccess.valid
      (by omega) (by change 672 + off + 16 ≤ 1600; omega) _ ⟨frame, inside⟩
  · exact fun state => workspace_disjoint call off 16 768 16 before (by decide) _ ⟨inside, state⟩

end Crypto.AES128GCMAE.RISCV64
