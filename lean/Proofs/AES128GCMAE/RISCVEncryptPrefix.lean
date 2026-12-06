import Proofs.AES128GCMAE.RISCVEncryptValues
import Proofs.AES128GCMAE.RISCVInitialGrants
import Proofs.AES128GCMAE.RISCVStages

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR (blockInPlanes readCounter readCounter_block schedulePlanes_block)
open Crypto.AES128CTR.RISCV64 (runDecoded observations encrypt4Keys encryptStackRegion encryptDataRegion encryptEvents
  executeEncrypt4 encrypt4Budget CtrXorSchedule ctrStackRegion ctrXorEvents executeCtrXor ctrXorStart ctrBatches
  ctrRemaining ctr_xor_separation_of_regions ctr_xor_entry_effect)
open Crypto.AES128GCMAE.ARM64 (blockAt)
open Crypto.Reference (gcmRequired aes128Expand gcmJ0)
open EthLib.Cryptography.Aes (cipher inc roundKey)
open EthLib.Base.ByteOrder (toBE)

structure InitialValues {base : Addr} (call : Invocation base) (s : CPU) : Prop where
  h : blockAt s.mem (wrapperStack call.cpu + 704#64) = cipher 10 (aes128Expand call.key) (toBE 16 0)
  mask : blockAt s.mem (wrapperStack call.cpu + 720#64) = cipher 10 (aes128Expand call.key) (gcmJ0 call.iv)
  accum : blockAt s.mem (wrapperStack call.cpu + 768#64) = toBE 16 0

def encryptPrefixBudget (n : Nat) : Nat := 26 + encrypt4Budget + 9 + 79 + (344 + encrypt4Budget) * ((n + 63) / 64)

structure EncryptPrefixTrace {base : Addr} (call : Invocation base) (expanded : CPU) (events : List (List Access)) : Prop where
  phases : ∃ (first after ctr : CPU) (firstPrior ctrPrior : List (List Access)),
    NativePath call call.cpu firstPrior first ∧ PlacedInitialCipher call first ∧ InitialCipherResult call first after ∧
    NativePath call call.cpu ctrPrior ctr ∧ PlacedCiphertext call ctr ∧ CtrXorSchedule ctr (aes128Expand call.key) ∧
    first = runDecoded initialArgs expanded ∧ after = executeEncrypt4 first ∧ ctr = runDecoded ciphertextArgs after ∧
    events = ((observations initialArgs expanded ++ encryptEvents first) ++ observations ciphertextArgs after) ++ ctrXorEvents ctr
  bounded : events.length ≤ encryptPrefixBudget call.plaintext.bytes.size

private theorem ciphertext_initial_values {base : Addr} (call : Invocation base) {first after ctr out : CPU}
    (ready : PlacedInitialCipher call first) (result : InitialCipherResult call first after)
    (placed : PlacedCiphertext call ctr) (correct : CiphertextResult call ctr out)
    (memory : ctr.mem = after.mem)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (zero : blockAt first.mem (wrapperStack call.cpu + 704#64) = Vector.replicate 16 (0 : UInt8))
    (j0 : blockAt first.mem (wrapperStack call.cpu + 720#64) = gcmJ0 call.iv)
    (accum : blockAt first.mem (wrapperStack call.cpu + 768#64) = Vector.replicate 16 (0 : UInt8)) :
    InitialValues call out := by
  have h := result.blocks 0
  have mask := result.blocks 1
  rw [block_words, block_words] at h mask
  have convert : Vector.replicate 16 (0 : UInt8) = toBE 16 0 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [ctr_keeps_block call placed correct 704 (by decide) room, memory]
    simpa only [show (0 : Fin 4).val = 0 from rfl, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
      zero, convert] using h
  · rw [ctr_keeps_block call placed correct 720 (by decide) room, memory]
    simpa only [show (1 : Fin 4).val = 1 from rfl, Nat.mul_one, BitVec.ofNat_eq_ofNat, BitVec.add_assoc,
      BitVec.reduceAdd, j0] using mask
  · rw [ctr_keeps_block call placed correct 768 (by decide) room, memory,
      initial_cipher_keeps_block call ready result 768 (by decide) (by decide), accum]
    exact convert

private theorem prefix_memory {base : Addr} (call : Invocation base) {entry expanded first after ctr out : CPU}
    (expandedKeys : ExpansionResult call entry expanded) (firstMemory : first.mem = initialMemory expanded)
    (ready : PlacedInitialCipher call first) (result : InitialCipherResult call first after)
    (placed : PlacedCiphertext call ctr) (correct : CiphertextResult call ctr out) (memory : ctr.mem = after.mem) :
    ∀ p, ¬(workingRegion call.cpu).Contains p → ¬(ciphertextPayload call).Contains p →
      out.mem.cells p = expanded.mem.cells p := by
  intro p away offOutput
  obtain ⟨stack, data, _⟩ := first_cipher_regions call ready
  have ciphertext := correct.frame p (by rw [ciphertext_stack call placed]; exact outside_work call p away 64 608 (by decide)) offOutput
  have cipher := result.frame p (by rw [stack]; exact outside_work call p away 240 432 (by decide))
    (by rw [data]; exact outside_work call p away 1376 64 (by decide))
  rw [memory] at ciphertext
  rw [firstMemory] at cipher
  exact ciphertext.trans (cipher.trans (initial_memory_frame call expandedKeys.stack p
    (outside_work_slot call p away 704 112 (by decide))))

attribute [local irreducible] runDecoded executeEncrypt4 executeCtrXor encryptEvents ctrXorEvents

set_option maxRecDepth 11000 in
theorem encrypt_prefix {base : Addr} (call : Invocation base) {entry expanded : CPU} {prior : List (List Access)}
    (path : NativePath call call.cpu prior expanded) (expandedKeys : ExpansionResult call entry expanded)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ ctr out events, NativePath call expanded events out ∧ CiphertextResult call ctr out ∧
      InitialValues call out ∧ EncryptPrefixTrace call expanded events ∧
      (∀ p, ¬(workingRegion call.cpu).Contains p → ¬(ciphertextPayload call).Contains p → out.mem.cells p = expanded.mem.cells p) := by
  let first := runDecoded initialArgs expanded
  let after := executeEncrypt4 first
  let ctr := runDecoded ciphertextArgs after
  have initialized := initialize_native call path expandedKeys
  have placedFirst := place_initial_cipher call expandedKeys
  have into := path.add_wrapper initialized
  have firstKeys (r : Fin 11) (b : Fin 4) : blockInPlanes (encrypt4Keys first r) b =
      roundKey (Nr := 10) (aes128Expand call.key) r.val (by omega) := by
    change blockInPlanes (encrypt4Keys (runDecoded initialArgs expanded) r) b = _
    rw [initialized_schedule call expandedKeys r]
    exact schedulePlanes_block call.key r b
  obtain ⟨cipher, count, encrypted⟩ := initial_encrypt4 call into placedFirst firstKeys
  have afterCipher := into.add_cipher cipher
  obtain ⟨args, placed⟩ := ciphertext_entry call afterCipher encrypted
  have afterArgs := afterCipher.add_wrapper args
  have memory : ctr.mem = after.mem := (ciphertext_args_effect after).memory
  have counter : (readCounter ctr.mem (ctr.reg 11#5)).block = inc 32 (gcmJ0 call.iv) := by
    rw [placed.counter, readCounter_block]
    change blockAt ctr.mem (wrapperStack call.cpu + 800#64) = _
    rw [memory, initial_cipher_keeps_block call placedFirst encrypted 800 (by decide) (by decide)]
    exact initialized_counter call path expandedKeys
  have keys := ciphertext_keys call expandedKeys placedFirst rfl encrypted placed memory
  obtain ⟨running, bodyCount, correct⟩ := ciphertext_run call afterArgs placed room keys counter
  have trace := NativePath.wrapper initialized (call.permissions.preserved path.keeps_permission)
    (NativePath.aes cipher (call.permissions.preserved into.keeps_permission) (into.keeps_cipher call)
      (fun r => into.keeps_placement (call.cipherPlacement r))
      (NativePath.wrapper args (call.permissions.preserved afterCipher.keeps_permission)
        (NativePath.aes running (call.permissions.preserved afterArgs.keeps_permission) (afterArgs.keeps_cipher call)
          (fun r => afterArgs.keeps_placement (call.cipherPlacement r)) (.done _))))
  refine ⟨ctr, executeCtrXor ctr, _, trace, correct,
    ciphertext_initial_values call placedFirst encrypted placed correct memory room
      (initialized_zero call expandedKeys) (initialized_j0 call path expandedKeys) (initialized_accumulator call expandedKeys),
    ⟨⟨first, after, ctr, _, _, into, placedFirst, encrypted, afterArgs, placed, keys, rfl, rfl, rfl, ?_⟩, ?_⟩,
    prefix_memory call expandedKeys (initial_arguments_effect expanded).memory placedFirst encrypted placed correct memory⟩
  · simp only [List.append_nil, List.append_assoc]
    rfl
  · simp only [List.length_append, List.length_nil, Crypto.AES128CTR.RISCV64.observations_length, Nat.add_zero,
      show initialArgs.length = 26 by decide +kernel, show ciphertextArgs.length = 9 by decide +kernel]
    obtain ⟨layout, separate⟩ := ciphertext_geometry call afterArgs placed room
    have access := ctr_xor_separation_of_regions (aesBase base) ctr (aes128Expand call.key) placed.pc (aes_aligned call)
      layout.layout separate keys
    have entered := ctr_xor_entry_effect (aesBase base) ctr placed.pc access.counter
    have batches : ctrBatches (ctrXorStart ctr) = (call.plaintext.bytes.size + 63) / 64 := by
      unfold ctrBatches ctrRemaining
      rw [entered.count, placed.count]
    change (ctrXorEvents ctr).length ≤ 79 + (344 + encrypt4Budget) * ctrBatches (ctrXorStart ctr) at bodyCount
    rw [batches] at bodyCount
    unfold encryptPrefixBudget
    change (26 + ((encryptEvents first).length + (9 + (ctrXorEvents ctr).length))) ≤ _
    change (encryptEvents first).length ≤ encrypt4Budget at count
    omega

end Crypto.AES128GCMAE.RISCV64
