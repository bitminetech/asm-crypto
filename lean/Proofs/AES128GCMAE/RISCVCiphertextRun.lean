import Proofs.AES128GCMAE.RISCVCiphertextEntry
import Proofs.AES128CTR.RISCV64CtrGeometry

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ChaCha20 (atByte)
open Crypto.AES128CTR (readCounter)
open Crypto.AES128CTR.RISCV64 (CtrNativeRun CtrXorSchedule ctrXorEvents executeCtrXor ctrBatches ctrXorStart
  ctrStackRegion ctrTargetRegion ctr_floor ctr_xor_separation_of_regions ctr_xor_access_of_regions
  ctr_cipher_for_batches_of_regions ctr_xor_observed encrypt4Budget)
open Crypto.Reference (aes128Expand gcmJ0 gcmCiphertext gcmCiphertext_size gcmRequired)
open EthLib.Cryptography.Aes (inc)

structure CiphertextResult {base : Addr} (call : Invocation base) (s out : CPU) : Prop where
  returns : out.pc = wrapperPC base 0xe0
  stack : out.reg 2#5 = wrapperStack call.cpu
  work : WorkRegisters call.cpu out
  payload : out.reg 23#5 = (ciphertextPayload call).base
  bytes : ∀ i : Fin call.plaintext.bytes.size,
    out.mem.read8 (atByte (ciphertextPayload call).base i.val) =
      (gcmCiphertext (aes128Expand call.key) call.iv call.plaintext.bytes)[i.val]!.toBitVec
  frame : ∀ p, ¬(ctrStackRegion s).Contains p → ¬(ciphertextPayload call).Contains p →
    out.mem.cells p = s.mem.cells p

attribute [local irreducible] executeCtrXor ctrXorEvents ctrXorStart

set_option maxRecDepth 11000 in
theorem ciphertext_run {base : Addr} (call : Invocation base) {s : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior s) (placed : PlacedCiphertext call s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (keys : CtrXorSchedule s (aes128Expand call.key))
    (counter : (readCounter s.mem (s.reg 11#5)).block = inc 32 (gcmJ0 call.iv)) :
    let out := executeCtrXor s
    CtrNativeRun (aesBase base) s (ctrXorEvents s) out ∧
      (ctrXorEvents s).length ≤ 79 + (344 + encrypt4Budget) * ctrBatches (ctrXorStart s) ∧ CiphertextResult call s out := by
  let schedule := aes128Expand call.key
  obtain ⟨regions, apart⟩ := ciphertext_geometry call path placed room
  have access := ctr_xor_separation_of_regions (aesBase base) s schedule placed.pc (aes_aligned call) regions.layout apart keys
  have back : (s.reg 1#5).toNat % 2 = 0 := by
    rw [placed.link, wrapperPC]
    exact aligned_offset _ 0xe0 2 (by decide) call.aligned (by decide)
  have input := path.input_encoding call
  have read (i : Nat) (fit : i < call.plaintext.bytes.size) :
      s.mem.read8 (atByte (s.reg 12#5) i) = call.plaintext.bytes[i].toBitVec := by
    rw [placed.source]
    have octet := input.bytes ⟨i, fit⟩
    rw [getElem!_pos call.plaintext.bytes i fit] at octet
    simpa only [inputPayload, regionSlice, inputBuffer, atByte, BitVec.add_assoc, ← BitVec.ofNat_add] using octet
  obtain ⟨run, count, value⟩ := ctr_xor_observed (aesBase base) s schedule call.plaintext.bytes encrypt4Budget
    placed.pc (aes_aligned call) back (path.keeps_cipher call)
    (aes_fetch call (fun r => path.keeps_placement (call.cipherPlacement r))) placed.count.symm read
    (ctr_xor_access_of_regions (aesBase base) s schedule placed.pc (aes_aligned call) access regions)
    (fun i fit {_} front => ctr_cipher_for_batches_of_regions (aesBase base) s schedule placed.pc (aes_aligned call) access regions i fit front)
  refine ⟨run, count, ⟨value.link.trans placed.link, value.stack.trans placed.stack, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · exact (value.registers ⟨3, by decide⟩).trans placed.work.iv
  · exact (value.registers ⟨4, by decide⟩).trans placed.work.input
  · exact (value.registers ⟨5, by decide⟩).trans placed.work.associated
  · exact (value.registers ⟨6, by decide⟩).trans placed.work.output
  · exact (value.registers ⟨7, by decide⟩).trans placed.work.count
  · exact (value.registers ⟨8, by decide⟩).trans placed.payload
  · intro i
    have byte := value.payload i.val i.isLt
    simp only [placed.target, placed.mode, counter, show (1#64 : Addr) ≠ 0#64 by decide, if_false] at byte
    have fit : i.val < (gcmCiphertext schedule call.iv call.plaintext.bytes).size := by rw [gcmCiphertext_size]; exact i.isLt
    rw [getElem!_pos (gcmCiphertext schedule call.iv call.plaintext.bytes) _ fit]
    exact byte
  · intro p offStack offOutput
    have stack := caller_outside_delta _ (stackRegion_valid _ _ regions.available) p offStack
    change 608 ≤ (p - (ctrStackRegion s).base).toNat at stack
    rw [ctr_floor] at stack
    have atOutput : ctrTargetRegion s = ciphertextPayload call := by
      rw [ctrTargetRegion, placed.target, placed.count]
      rfl
    have limit := caller_outside_delta _ (atOutput ▸ regions.targetValid) p offOutput
    exact value.memory p (by rw [placed.target]; exact limit) stack

end Crypto.AES128GCMAE.RISCV64
