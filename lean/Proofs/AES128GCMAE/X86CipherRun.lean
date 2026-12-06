import Proofs.AES128GCMAE.X86CipherSetup
import Proofs.AES128CTR.X86CtrXorReplay
import Proofs.AES128CTR.X86CtrCipherReplay

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR (readCounter)
open Crypto.AES128CTR.X86_64 (CtrXorSchedule ctr_xor_separation_of_regions ctr_xor_access_of_regions ctr_batches_regions
  ctr_xor_observed ctr_cipher_native encrypt_permissions_of_regions ctr_xor_leaf_effect ctr_xor_entry_effect
  ctrBatches ctrRemaining ctrXorStart ctrXorEvents ctrStackAllocation ctrTargetRegion executeCtrXor encrypt4Budget)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Reference (aes128Expand gcmCiphertext gcmCiphertext_size gcmJ0 gcmRequired)
open EthLib.Cryptography.Aes (inc)

structure CiphertextResult {base : Val} (call : Invocation base) (entry out : Cpu) : Prop where
  returns : out.rip = wrapperPC base 0x133
  rsp : out.regs.get .rsp = wrapperStack call.cpu
  live : out.ms = none
  work : WorkRegisters call.cpu out
  bytes : ∀ i (fit : i < call.plaintext.bytes.size), out.mem.read (atByte (ciphertextPayload call).base i) =
    ((gcmCiphertext (aes128Expand call.key) call.iv call.plaintext.bytes)[i]'(by rwa [gcmCiphertext_size])).toBitVec
  frame : ∀ p, ¬(ctrStackAllocation entry).Contains p → ¬(ciphertextPayload call).Contains p → out.mem.read p = entry.mem.read p

def ctrBudget (n : Nat) : Nat := 26 + (229 + encrypt4Budget) * ((n + 63) / 64)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4900000 in
theorem encrypt_ciphertext {base : Val} (call : Invocation base) {s : Cpu} {prior : List Event}
    (start : LinkedReplay (family base) call.authority call.cpu prior s) (placed : PlacedCiphertext call s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (keys : CtrXorSchedule s (aes128Expand call.key))
    (counter : (readCounter (byteView s.mem) (s.regs.get .rsi)).block = inc 32 (gcmJ0 call.iv)) :
    let out := executeCtrXor s .low32
    LinkedReplay (family base) call.authority s (ctrXorEvents s .low32) out ∧
      (ctrXorEvents s .low32).length ≤ ctrBudget call.plaintext.bytes.size ∧ CiphertextResult call s out := by
  let out := executeCtrXor s .low32
  let schedule := aes128Expand call.key
  obtain ⟨regions, layout⟩ := ciphertext_regions call placed room
  have loaded := call.images.kept call.imagesAllowed start
  have prepared := ctr_xor_separation_of_regions (aesBase base) s .low32 schedule placed.live placed.pc layout
    placed.mode call.aesSpan (literals_kept call start) keys
  have permission := ctr_xor_access_of_regions (aesBase base) call.authority s .low32 schedule placed.live placed.pc
    placed.mode prepared regions
  have code := cipher_images loaded
  have fetch := cipher_rights call.imagesAllowed
  have back : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
    rw [placed.resume]
    exact (call.imagesAllowed .wrapper).code 0x133 (by decide +kernel) |>.1
  have source := input_encoding_kept call start
  have encoded (i : Nat) (inside : i < call.plaintext.bytes.size) :
      s.mem.read (atByte (s.regs.get .rdx) i) = call.plaintext.bytes[i].toBitVec := by
    rw [placed.input]
    simp only [inputPayload, regionSlice, inputBuffer, atByte, BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa only [getElem!_pos call.plaintext.bytes i inside] using source.bytes ⟨i, inside⟩
  obtain ⟨path, limit⟩ := ctr_xor_observed (aesBase base) call.authority s .low32 schedule call.plaintext.bytes
    encrypt4Budget placed.live placed.pc back placed.mode placed.count.symm encoded permission code fetch
    (fun i h => ctr_cipher_native (aesBase base) call.authority _ .low32 fetch (permission.iteration i h).execute.encrypt
      (encrypt_permissions_of_regions _ _ _ (ctr_batches_regions _ _ _ _ _ placed.live placed.pc placed.mode prepared regions i h).2
        call.literalsAllowed))
  obtain ⟨bytes, sp, pc, live, saved, frame⟩ := ctr_xor_leaf_effect (aesBase base) s .low32 schedule call.plaintext.bytes
    placed.live placed.pc back placed.mode placed.count.symm encoded prepared
  have stack : out.regs.get .rsp = wrapperStack call.cpu := by rw [sp, placed.rsp, BitVec.sub_add_cancel]
  refine ⟨cipher_path path, ?_, ⟨pc.trans placed.resume, stack, live, placed.work.saved saved, ?_, ?_⟩⟩
  · have begins := ctr_xor_entry_effect (aesBase base) s placed.live placed.pc prepared.counter
    have count : ctrRemaining (ctrXorStart s) = call.plaintext.bytes.size := (congrArg BitVec.toNat begins.count).trans placed.count
    simpa only [ctrBudget, ctrBatches, count] using limit
  · intro i fits
    simpa only [gcmCiphertext, schedule, counter, placed.output] using bytes i fits
  · intro p offStack target
    have offOutput : ¬(ctrTargetRegion s).Contains p := by
      unfold ctrTargetRegion
      rwa [placed.output, placed.count]
    have ring := caller_outside_delta _ layout.targetValid p offOutput
    exact frame p (by simpa only [ctrTargetRegion, placed.count] using ring) ((show 544 ≤ 552 by decide).trans (caller_outside_delta _ layout.stackValid p offStack))

end Crypto.AES128GCMAE.X86_64
