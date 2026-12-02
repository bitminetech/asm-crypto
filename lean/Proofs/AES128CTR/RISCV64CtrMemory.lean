import Proofs.AES128CTR.RISCV64CtrLoop

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Reference (AES128Schedule)
open Crypto.ChaCha20 (atByte XorWrites)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.ARM64.Imported (read8_of_cell)
open EthLib.Cryptography.Aes (roundKey)

structure OutsideCtrBatch (s : CPU) (p : BitVec 64) : Prop where
  buffer : 64 ≤ (p - s.reg 2#5).toNat
  work : 432 ≤ (p - (s.reg 2#5 - 432#64)).toNat

theorem OutsideCtrBatch.of_stack {s t : CPU} {p : BitVec 64} (stack : s.reg 2#5 = t.reg 2#5)
    (outside : OutsideCtrBatch t p) : OutsideCtrBatch s p := by
  constructor <;> rw [stack]
  · exact outside.buffer
  · exact outside.work

def CtrIterationKeys (s : CPU) (schedule : AES128Schedule) : Prop :=
  ∀ (r : Fin 11) (b : Fin 4), blockInPlanes (readPlanesAt (ctrStaged s)
    (s.reg 9#5 + BitVec.ofNat 64 (64 * r.val))) b = roundKey (Nr := 10) schedule r.val (by omega)

theorem block_byte_of_memory (s : CPU) (p : BitVec 64) (i : Fin 64) :
    ((blockInWords (readPlanesAt s p) ⟨i.val / 16, by have := i.isLt; omega⟩)[i.val % 16]'(by omega)).toBitVec =
      s.mem.read8 (atByte p i.val) := by
  have lane : 16 * (i.val / 16) + i.val % 16 = i.val := by omega
  have address : mixLaneAddress p ⟨i.val / 8, by have := i.isLt; omega⟩ + BitVec.ofNat 64 (i.val % 8) = atByte p i.val := by
    have byte : 8 * (i.val / 8) + i.val % 8 = i.val := by omega
    simp only [mixLaneAddress, atByte, BitVec.add_assoc, ← BitVec.ofNat_add, byte]
  simp only [blockInWords, Vector.getElem_ofFn, lane, UInt8.toBitVec_ofBitVec, readPlanesAt]
  exact (read64_byte s.mem _ ⟨i.val % 8, by omega⟩).trans (congrArg s.mem.read8 address)

theorem ctr_batch_stream_byte (base : BitVec 64) (s : CPU) (schedule : AES128Schedule)
    (effect : CtrIterationResult base s) (keys : CtrIterationKeys s schedule) (i : Fin 64) :
    (ctrCipherBatch s).mem.read8 (atByte (s.reg 2#5) i.val) =
      ((batchStream schedule (counterRegisters s) (ctrMode s) 0)[i]).toBitVec := by
  rw [← block_byte_of_memory]
  rw [ctr_iteration_block_ref base s schedule effect ⟨i.val / 16, by have := i.isLt; omega⟩ (fun r => keys r _)]
  change _ = ((batchStream schedule (counterRegisters s) (ctrMode s) 0)[i.val]'i.isLt).toBitVec
  simp only [batchStream, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add, counterBlock, CounterWords.repeat_block]

attribute [local irreducible] ctrCipherBatch runCtrIteration ctrStaged

def CtrIterationPayload (s out : CPU) (schedule : AES128Schedule) : Prop :=
    (∀ (i : Nat) (within : i < ctrChunkSize s), OutsideCtrBatch s (atByte (copySource s) i) →
      out.mem.read8 (atByte (copyTarget s) i) = s.mem.read8 (atByte (copySource s) i) ^^^
        ((batchStream schedule (counterRegisters s) (ctrMode s) 0)[i]'(lt_of_lt_of_le within (Nat.min_le_left ..))).toBitVec) ∧
    (∀ p, OutsideCtrBatch s p → ctrChunkSize s ≤ (p - copyTarget s).toNat → out.mem.cells p = s.mem.cells p)

private theorem ctr_payload_from_frame (s cipher out : CPU) (schedule : AES128Schedule)
    (writes : XorWrites (copySource s) (s.reg 2#5) (copyTarget s) (ctrChunkSize s) cipher.mem out.mem)
    (frame : ∀ p, OutsideCtrBatch s p → cipher.mem.cells p = s.mem.cells p)
    (stream : ∀ i : Fin 64, cipher.mem.read8 (atByte (s.reg 2#5) i.val) =
      ((batchStream schedule (counterRegisters s) (ctrMode s) 0)[i]).toBitVec) : CtrIterationPayload s out schedule := by
  refine ⟨?_, fun p off apart => (writes.2 p apart).trans (frame p off)⟩
  intro i within off
  rw [writes.1 i within, read8_of_cell _ (frame _ off)]
  exact congrArg (_ ^^^ ·) (stream ⟨i, lt_of_lt_of_le within (Nat.min_le_left ..)⟩)

set_option maxRecDepth 8192 in
theorem ctr_iteration_payload (base : BitVec 64) (s : CPU) (schedule : AES128Schedule)
    (effect : CtrIterationResult base s) (keys : CtrIterationKeys s schedule) :
    CtrIterationPayload s (runCtrIteration s) schedule :=
  ctr_payload_from_frame s (ctrCipherBatch s) (runCtrIteration s) schedule effect.writes
    (fun p off => effect.cipherFrame p off.buffer off.work) (ctr_batch_stream_byte base s schedule effect keys)

end Crypto.AES128CTR.RISCV64
