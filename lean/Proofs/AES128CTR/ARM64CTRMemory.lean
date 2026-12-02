import Proofs.AES128CTR.ARM64CTRLoop
import Proofs.AES128CTR.ARM64BatchFrame

namespace Crypto.AES128CTR.ARM64

open Crypto.ChaCha20 (atByte XorWrites)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.Reference (AES128Schedule)

theorem OutsideCtrBatch.of_stack {s t : Arm64.State} {p : BitVec 64} (stack : s.sp = t.sp)
    (outside : OutsideCtrBatch t p) : OutsideCtrBatch s p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [stack]
  · exact outside.batch
  · exact outside.saved
  · exact outside.substitution
  · exact outside.substitutionSaved
  · exact outside.columns

attribute [local irreducible] ctrBatchStart batchEncryptEntry runCtrIteration ctrCipherBatch executeEncrypt4

theorem ctr_cipher_batch_cells (s : Arm64.State) (access : CtrIterationAccess s) (p : BitVec 64)
    (outside : OutsideCtrBatch s p) : (ctrCipherBatch s).mem.cells p = s.mem.cells p := by
  let start := ctrBatchStart s
  have ready := ctr_batch_start_effect s access.active
  have stack : start.sp = s.sp := ready.2.2.1
  have mem : start.mem = s.mem := ready.2.1
  have grants : ∀ i : Fin 8, start.mem.canWrite (start.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [stack, mem]
    exact access.stageWrite i
  have frame := ctr_batch_cells start ready.1 grants access.frame access.calls p (outside.of_stack stack)
  have original := congrArg (fun m : Arm64.Memory => m.cells p) mem
  rw [ctrCipherBatch, executeCtrBatch]
  exact frame.trans original

theorem block_byte_of_memory (s : Arm64.State) (p : BitVec 64) (i : Fin 64) :
    ((blockInWords (planeFrom s p) ⟨i.val / 16, by have := i.isLt; omega⟩)[i.val % 16]'(by omega)).toBitVec =
      s.mem.read8 (atByte p i.val) := by
  have lane : 16 * (i.val / 16) + i.val % 16 = i.val := by omega
  have address : planeAddress p ⟨i.val / 8, by have := i.isLt; omega⟩ + BitVec.ofNat 64 (i.val % 8) =
      atByte p i.val := by
    have byte : 8 * (i.val / 8) + i.val % 8 = i.val := by omega
    simp only [planeAddress, atByte, BitVec.add_assoc, ← BitVec.ofNat_add, byte]
  simp only [blockInWords, Vector.getElem_ofFn, lane, UInt8.toBitVec_ofBitVec, planeFrom]
  exact (read64_byte s.mem _ ⟨i.val % 8, by omega⟩).trans (congrArg s.mem.read8 address)

theorem ctr_batch_stream_byte (s : Arm64.State) (schedule : AES128Schedule)
    (cipher : ∀ b : Fin 4, blockInWords (planeFrom (ctrCipherBatch s) s.sp) b =
      EthLib.Cryptography.Aes.cipher 10 schedule
        (Nat.repeat (EthLib.Cryptography.Aes.inc (ctrMode s).width) b.val (counterRegisters s).block))
    (i : Fin 64) :
    (ctrCipherBatch s).mem.read8 (atByte s.sp i.val) =
      ((batchStream schedule (counterRegisters s) (ctrMode s) 0)[i]).toBitVec := by
  rw [← block_byte_of_memory (ctrCipherBatch s) s.sp i, cipher]
  change _ = ((batchStream schedule (counterRegisters s) (ctrMode s) 0)[i.val]'i.isLt).toBitVec
  simp only [batchStream, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add, counterBlock, CounterWords.repeat_block]

private theorem transport_payload (before cipher out : Arm64.Memory) (source stream target : BitVec 64)
    (count : Nat) (fits : count ≤ 64) (bytes : Vector UInt8 64) (outside : BitVec 64 → Prop)
    (stores : XorWrites source stream target count cipher out)
    (frame : ∀ p, outside p → cipher.cells p = before.cells p)
    (keystream : ∀ i : Fin 64, cipher.read8 (atByte stream i.val) = bytes[i].toBitVec) :
    (∀ (i : Nat) (within : i < count), outside (atByte source i) →
      out.read8 (atByte target i) = before.read8 (atByte source i) ^^^ (bytes[i]'(lt_of_lt_of_le within fits)).toBitVec) ∧
    (∀ p, outside p → count ≤ (p - target).toNat → out.cells p = before.cells p) := by
  refine ⟨?_, ?_⟩
  · intro i within separate
    have src : cipher.read8 (atByte source i) = before.read8 (atByte source i) :=
      Crypto.ARM64.Imported.read8_of_cell _ (frame _ separate)
    rw [stores.1 i within, src]
    exact congrArg (_ ^^^ ·) (keystream ⟨i, lt_of_lt_of_le within fits⟩)
  · intro p separate target
    exact (stores.2 p target).trans (frame p separate)

theorem ctr_iteration_payload (s : Arm64.State) (schedule : AES128Schedule) (access : CtrIterationAccess s)
    (keys : ∀ (r : Fin 11) (b : Fin 4),
      blockInPlanes (encrypt4Schedule (batchEncryptEntry (ctrBatchStart s)) r) b =
        EthLib.Cryptography.Aes.roundKey (Nr := 10) schedule r.val (by omega)) :
    let out := runCtrIteration s
    let count := min 64 (remaining s)
    (∀ (i : Nat) (within : i < count), OutsideCtrBatch s (atByte (s.readReg64 .x20) i) →
      out.mem.read8 (atByte (s.readReg64 .x21) i) = s.mem.read8 (atByte (s.readReg64 .x20) i) ^^^
        ((batchStream schedule (counterRegisters s) (ctrMode s) 0)[i]'(lt_of_lt_of_le within (Nat.min_le_left ..))).toBitVec) ∧
    (∀ p, OutsideCtrBatch s p → count ≤ (p - s.readReg64 .x21).toNat → out.mem.cells p = s.mem.cells p) := by
  exact transport_payload s.mem (ctrCipherBatch s).mem (runCtrIteration s).mem
    (s.readReg64 .x20) s.sp (s.readReg64 .x21) (min 64 (remaining s)) (Nat.min_le_left ..)
    (batchStream schedule (counterRegisters s) (ctrMode s) 0) (OutsideCtrBatch s)
    (ctr_iteration_effect s access schedule keys).2.1 (ctr_cipher_batch_cells s access)
    (ctr_batch_stream_byte s schedule (ctr_iteration_effect s access schedule keys).1)

end Crypto.AES128CTR.ARM64
