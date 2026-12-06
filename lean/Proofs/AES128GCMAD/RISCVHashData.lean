import Proofs.AES128GCMAD.RISCVHashRun
import Proofs.AES128GCMAD.RISCVFirstMaterial
import Proofs.AES128GCMAD.RISCVLengthsValue
import Proofs.AES128GCMAE.RISCVHashData

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.AES128GCMAE.RISCV64 (wrapperStack message_equals block_message padded_block full_words_value)
open Crypto.Reference (aes128Expand gcmBlockValue gcmEncryptedPayload gcmEncryptedPayload_size gcmJ0 gcmLengths)
open EthLib.Base.ByteOrder (toBE)
open EthLib.Cryptography.Aes (Block cipher inc roundKey)
open Crypto.AES128CTR (blockInPlanes)
open Crypto.AES128CTR.RISCV64 (readPlanesAt mixLaneAddress)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open AES128GHASH.RV64 (fullWords message)

theorem associated_message {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) :
    message s.mem (aadPayload call).base (aadPayload call).bytes = call.associated.bytes := by
  apply message_equals _ _ _ _ rfl
  intro i fit
  have read := (aad_encoding_kept call path).bytes ⟨i, fit⟩
  simpa only [aadPayload, regionSlice, BitVec.ofNat_add, BitVec.add_assoc, getElem!_pos call.associated.bytes i fit] using read

theorem ciphertext_message {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) :
    message s.mem (ciphertextPayload call).base (ciphertextPayload call).bytes = gcmEncryptedPayload call.sealed.bytes := by
  apply message_equals _ _ _ _ (gcmEncryptedPayload_size _).symm
  intro i fit
  have original : i < call.sealed.bytes.size := by rw [gcmEncryptedPayload_size] at fit; omega
  have read := (input_encoding_kept call path).bytes ⟨i, original⟩
  change _ = ((call.sealed.bytes.extract 0 (call.sealed.bytes.size - 16))[i]'fit).toBitVec
  simp only [ByteArray.getElem_extract, Nat.zero_add]
  simpa only [ciphertextPayload, regionSlice, BitVec.ofNat_add, BitVec.add_assoc,
    getElem!_pos call.sealed.bytes i original] using read

def referenceHashKey {base : Addr} (call : Invocation base) : AES128GHASH.Block :=
  gcmBlockValue (cipher 10 (aes128Expand call.key) (toBE 16 0))

def referenceMask {base : Addr} (call : Invocation base) : Block :=
  cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)

structure PayloadMaterial {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  counter : blockAt s.mem (wrapperStack call.cpu + 800#64) = inc 32 (gcmJ0 call.iv)
  keys : ∀ (r : Fin 11) (b : Fin 4),
    blockInPlanes (readPlanesAt s (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val))) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega)

theorem block_cells {base : Addr} (call : Invocation base) {s out : CPU} (off : Nat) (fit : off + 16 ≤ 928)
    (frame : ∀ p, (workSlot call.cpu off 16).Contains p → out.mem.cells p = s.mem.cells p) :
    blockAt out.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) =
      blockAt s.mem (wrapperStack call.cpu + BitVec.ofNat 64 off) := by
  apply Vector.ext
  intro i bound
  simp only [blockAt, Vector.getElem_ofFn]
  congr 1
  exact read8_of_cell _ (frame _ (workspace_offset call off 16 i fit bound))

theorem PayloadMaterial.kept {base : Addr} {call : Invocation base} {s out : CPU} (material : PayloadMaterial call s)
    (memory : ∀ p, (workSlot call.cpu 0 704).Contains p ∨ (workSlot call.cpu 800 16).Contains p →
      out.mem.cells p = s.mem.cells p) : PayloadMaterial call out := by
  refine ⟨(block_cells call 800 (by decide) (fun p inCounter => memory p (.inr inCounter))).trans material.counter, ?_⟩
  intro r b
  have aligned : readPlanesAt out (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val)) =
      readPlanesAt s (wrapperStack call.cpu + BitVec.ofNat 64 (64 * r.val)) := by
    funext word
    unfold readPlanesAt
    apply read64_eq_of_cells
    intro byte
    let offset := 64 * r.val + 8 * word.val + byte.val
    have fit : offset < 704 := by have := r.isLt; have := word.isLt; have := byte.isLt; dsimp [offset]; omega
    have hit := workspace_offset call 0 704 offset (by decide) fit
    apply memory
    left
    simpa only [mixLaneAddress, offset, BitVec.ofNat_add, BitVec.add_assoc,
      show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] using hit
  rw [aligned]
  exact material.keys r b

structure HashState {base : Addr} (call : Invocation base) (s : CPU) (accum : AES128GHASH.Block) : Prop where
  stack : s.reg 2#5 = wrapperStack call.cpu
  work : WorkRegisters call s
  payload : s.reg 23#5 = (ciphertextPayload call).base
  value : (fullWords s.mem (workSlot call.cpu 768 16).base).pack = accum
  key : (fullWords s.mem (workSlot call.cpu 704 16).base).pack = referenceHashKey call
  mask : blockAt s.mem (wrapperStack call.cpu + 720#64) = referenceMask call
  material : PayloadMaterial call s

private theorem hash_keeps_slot {base : Addr} (call : Invocation base) {r : Region} {resume : Nat} {s out : CPU}
    (checked : HashResult call r resume s out) (off len : Nat) (fit : off + len ≤ 928)
    (apart : off + len ≤ 768 ∨ 784 ≤ off) (p : Addr) (hit : (workSlot call.cpu off len).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  apply checked.frame p
  · intro inStack
    rw [hashStack] at inStack
    rw [work_slot_position] at hit
    exact regionSlices_disjoint _ 640 32 (672 + off) len call.stackAccess.valid
      (by omega) (by change 672 + off + len ≤ 1600; omega) p ⟨inStack, hit⟩
  · intro inAcc
    exact apart.elim
      (fun left => workspace_disjoint call off len 768 16 left (by decide) p ⟨hit, inAcc⟩)
      (fun right => workspace_disjoint call 768 16 off len right fit p ⟨inAcc, hit⟩)

theorem HashState.updated {base : Addr} {call : Invocation base} {r : Region} {resume : Nat} {s out : CPU}
    {accum : AES128GHASH.Block} {data : ByteArray} (state : HashState call s accum)
    (checked : HashResult call r resume s out) (message_eq : message s.mem r.base r.bytes = data) :
    HashState call out (AES128GHASH.ethUpdate accum (referenceHashKey call) data) := by
  refine ⟨checked.stack, checked.work, checked.payload, ?_, ?_, ?_, ?_⟩
  · rw [checked.value, state.value, state.key, message_eq]
  · rw [full_words_value, show (workSlot call.cpu 704 16).base = wrapperStack call.cpu + 704#64 from rfl,
      block_cells call 704 (by decide)
      (fun p hit => hash_keeps_slot call checked 704 16 (by decide) (.inl (by decide)) p hit), ← full_words_value]
    exact state.key
  · exact (block_cells call 720 (by decide)
      (fun p hit => hash_keeps_slot call checked 720 16 (by decide) (.inl (by decide)) p hit)).trans state.mask
  · apply state.material.kept
    intro p hit
    exact hit.elim
      (hash_keeps_slot call checked 0 704 (by decide) (.inl (by decide)) p)
      (hash_keeps_slot call checked 800 16 (by decide) (.inr (by decide)) p)

end Crypto.AES128GCMAD.RISCV64
