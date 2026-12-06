import Proofs.AES128GCMAD.RISCVDecipherEntry
import Proofs.AES128CTR.RISCV64CtrGeometry

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ChaCha20 (atByte)
open Crypto.AES128CTR (readCounter)
open Crypto.AES128CTR.RISCV64 (CtrNativeRun CtrXorSchedule ctrXorEvents executeCtrXor ctrBatches ctrXorStart
  ctrRemaining ctr_xor_entry_effect ctrStackRegion ctrTargetRegion ctr_floor ctr_xor_separation_of_regions ctr_xor_access_of_regions
  ctr_cipher_for_batches_of_regions ctr_xor_observed encrypt4Budget)
open Crypto.Reference (aes128Expand gcmJ0 gcmCiphertext gcmCiphertext_size gcmEncryptedPayload gcmEncryptedPayload_size)
open Crypto.AES128GCMAE.RISCV64 (wrapperPC wrapperStack wrapperOutputCapacity)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.AES128CTR (readCounter_block)
open EthLib.Cryptography.Aes (inc)

structure DecipherResult {base : Addr} (call : Invocation base) (s out : CPU) : Prop where
  returns : out.pc = wrapperPC base 0x26c
  stack : out.reg 2#5 = wrapperStack call.cpu
  work : WorkRegisters call out
  payload : out.reg 23#5 = (ciphertextPayload call).base
  bytes : ∀ i : Fin (call.sealed.bytes.size - 16),
    out.mem.read8 (atByte (plaintextPayload call).base i.val) =
      (gcmCiphertext (aes128Expand call.key) call.iv (gcmEncryptedPayload call.sealed.bytes))[i.val]!.toBitVec
  frame : ∀ p, ¬(ctrStackRegion s).Contains p → ¬(plaintextPayload call).Contains p →
    out.mem.cells p = s.mem.cells p

attribute [local irreducible] executeCtrXor ctrXorEvents ctrXorStart

set_option maxRecDepth 11000 in
theorem decipher_run {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (placed : PlacedDecipher call s)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (wrapperOutputCapacity call.cpu).toNat)
    (material : PayloadMaterial call s) :
    let out := executeCtrXor s
    CtrNativeRun (aesBase base) s (ctrXorEvents s) out ∧
      (ctrXorEvents s).length ≤ 79 + (344 + encrypt4Budget) * ((call.sealed.bytes.size - 16 + 63) / 64) ∧
      DecipherResult call s out := by
  let schedule := aes128Expand call.key
  obtain ⟨regions, apart⟩ := decipher_geometry call path placed room
  have keys : CtrXorSchedule s schedule := by
    intro r lane
    rw [placed.keys]
    exact material.keys r lane
  have counter : (readCounter s.mem (s.reg 11#5)).block = inc 32 (gcmJ0 call.iv) := by
    rw [placed.counter, readCounter_block]
    exact material.counter
  have access := ctr_xor_separation_of_regions (aesBase base) s schedule placed.pc (aes_aligned call) regions.layout apart keys
  have back : (s.reg 1#5).toNat % 2 = 0 := by
    rw [placed.link, wrapperPC]
    exact aligned_offset _ 0x26c 2 (by decide) call.aligned (by decide)
  have input := input_encoding_kept call path
  have read (i : Nat) (fit : i < (gcmEncryptedPayload call.sealed.bytes).size) :
      s.mem.read8 (atByte (s.reg 12#5) i) = (gcmEncryptedPayload call.sealed.bytes)[i].toBitVec := by
    rw [placed.source]
    have bounded : i < call.sealed.bytes.size := by rw [gcmEncryptedPayload_size] at fit; omega
    have byte := input.bytes ⟨i, bounded⟩
    change _ = ((call.sealed.bytes.extract 0 (call.sealed.bytes.size - 16))[i]'fit).toBitVec
    simp only [ByteArray.getElem_extract, Nat.zero_add]
    simpa only [ciphertextPayload, regionSlice, atByte, BitVec.add_assoc, ← BitVec.ofNat_add,
      getElem!_pos call.sealed.bytes i bounded] using byte
  obtain ⟨run, count, value⟩ := ctr_xor_observed (aesBase base) s schedule (gcmEncryptedPayload call.sealed.bytes) encrypt4Budget
    placed.pc (aes_aligned call) back (path.keeps_cipher call)
    (aes_fetch call (fun r => path.keeps_placement (call.cipherPlacement r))) (placed.count.trans (gcmEncryptedPayload_size _).symm).symm read
    (ctr_xor_access_of_regions (aesBase base) s schedule placed.pc (aes_aligned call) access regions)
    (fun i fit {_} front => ctr_cipher_for_batches_of_regions (aesBase base) s schedule placed.pc (aes_aligned call) access regions i fit front)
  have entered := ctr_xor_entry_effect (aesBase base) s placed.pc access.counter
  have batches : ctrBatches (ctrXorStart s) = (call.sealed.bytes.size - 16 + 63) / 64 := by
    unfold ctrBatches ctrRemaining
    rw [entered.count, placed.count]
  rw [batches] at count
  refine ⟨run, count, ⟨value.link.trans placed.link, value.stack.trans placed.stack, ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩⟩
  · exact (value.registers ⟨2, by decide⟩).trans placed.work.arguments.key
  · exact (value.registers ⟨3, by decide⟩).trans placed.work.arguments.nonce
  · exact (value.registers ⟨4, by decide⟩).trans placed.work.arguments.sealed
  · exact (value.registers ⟨5, by decide⟩).trans placed.work.arguments.associated
  · exact (value.registers ⟨6, by decide⟩).trans placed.work.arguments.output
  · have kept : (executeCtrXor s).reg 22#5 = s.reg 22#5 := value.registers ⟨7, by decide⟩
    rw [kept]
    exact placed.work.count
  · exact (value.registers ⟨8, by decide⟩).trans placed.payload
  · intro i
    have byte := value.payload i.val (by simpa only [gcmEncryptedPayload_size] using i.isLt)
    simp only [placed.target, placed.mode, counter, show (1#64 : Addr) ≠ 0#64 by decide, if_false] at byte
    have fit : i.val < (gcmCiphertext schedule call.iv (gcmEncryptedPayload call.sealed.bytes)).size := by
      rw [gcmCiphertext_size, gcmEncryptedPayload_size]
      exact i.isLt
    rw [getElem!_pos (gcmCiphertext schedule call.iv (gcmEncryptedPayload call.sealed.bytes)) _ fit]
    exact byte
  · intro p offStack offOutput
    have stack := caller_outside_delta _ (stackRegion_valid _ _ regions.available) p offStack
    change 608 ≤ (p - (ctrStackRegion s).base).toNat at stack
    rw [ctr_floor] at stack
    have atOutput : ctrTargetRegion s = plaintextPayload call := by
      rw [ctrTargetRegion, placed.target, placed.count]
      rfl
    have limit := caller_outside_delta _ (atOutput ▸ regions.targetValid) p offOutput
    exact value.memory p (by rw [placed.target, gcmEncryptedPayload_size]; exact limit) stack

end Crypto.AES128GCMAD.RISCV64
