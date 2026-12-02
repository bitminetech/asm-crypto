import Proofs.AES128CTR.X86CtrLoop

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (AES128Schedule CTRIncrement)
open Crypto.ChaCha20 (atByte XorWrites)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open EthLib.Cryptography.Aes (roundKey)

structure OutsideCtrBatch (s : Cpu) (p : Val) : Prop where
  buffer : 64 ≤ (p - s.regs.get .rsp).toNat
  work : 424 ≤ (p - (s.regs.get .rsp - 424#64)).toNat

theorem OutsideCtrBatch.of_stack {s t : Cpu} {p : Val} (stack : s.regs.get .rsp = t.regs.get .rsp)
    (outside : OutsideCtrBatch t p) : OutsideCtrBatch s p := by
  constructor <;> rw [stack]
  · exact outside.buffer
  · exact outside.work

def CtrIterationKeys (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule) : Prop :=
  ∀ (r : Fin 11) (b : Fin 4), blockInPlanes (encryptReadPlanes (ctrStaged s mode)
    (s.regs.get .rbx + BitVec.ofNat 64 (64 * r.val))) b = roundKey (Nr := 10) schedule r.val (by omega)

theorem block_byte_of_memory (s : Cpu) (p : Val) (i : Fin 64) :
    ((blockInWords (encryptReadPlanes s p) ⟨i.val / 16, by have := i.isLt; omega⟩)[i.val % 16]'(by omega)).toBitVec =
      (byteView s.mem).read8 (atByte p i.val) := by
  have lane : 16 * (i.val / 16) + i.val % 16 = i.val := by omega
  have address : laneAddress p ⟨i.val / 8, by have := i.isLt; omega⟩ + BitVec.ofNat 64 (i.val % 8) = atByte p i.val := by
    have byte : 8 * (i.val / 8) + i.val % 8 = i.val := by omega
    simp only [laneAddress, atByte, BitVec.add_assoc, ← BitVec.ofNat_add, byte]
  simp only [blockInWords, Vector.getElem_ofFn, lane, UInt8.toBitVec_ofBitVec, encryptReadPlanes, byteView_read64]
  exact (read64_byte (byteView s.mem) _ ⟨i.val % 8, by omega⟩).trans (congrArg (byteView s.mem).read8 address)

theorem ctr_batch_stream_byte (base : Val) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (effect : CtrIterationResult base s mode) (keys : CtrIterationKeys s mode schedule) (i : Fin 64) :
    (byteView (ctrCipherBatch s mode).mem).read8 (atByte (s.regs.get .rsp) i.val) =
      ((batchStream schedule (counterRegisters s) mode 0)[i]).toBitVec := by
  rw [← block_byte_of_memory]
  rw [ctr_iteration_block_ref base s mode schedule effect ⟨i.val / 16, by have := i.isLt; omega⟩ (fun r => keys r _)]
  change _ = ((batchStream schedule (counterRegisters s) mode 0)[i.val]'i.isLt).toBitVec
  simp only [batchStream, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add, counterBlock, CounterWords.repeat_block]

attribute [local irreducible] ctrCipherBatch runCtrIteration ctrStaged

def CtrIterationPayload (s out : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule) : Prop :=
    (∀ (i : Nat) (within : i < ctrChunkSize s), OutsideCtrBatch s (atByte (copySource s) i) →
      (byteView out.mem).read8 (atByte (copyTarget s) i) = (byteView s.mem).read8 (atByte (copySource s) i) ^^^
        ((batchStream schedule (counterRegisters s) mode 0)[i]'(lt_of_lt_of_le within (Nat.min_le_left ..))).toBitVec) ∧
    (∀ p, OutsideCtrBatch s p → ctrChunkSize s ≤ (p - copyTarget s).toNat → (byteView out.mem).cells p = (byteView s.mem).cells p)

private theorem ctr_payload_from_frame (s cipher out : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (writes : XorWrites (copySource s) (s.regs.get .rsp) (copyTarget s) (ctrChunkSize s) (byteView cipher.mem) (byteView out.mem))
    (frame : ∀ p, OutsideCtrBatch s p → cipher.mem.read p = s.mem.read p)
    (stream : ∀ i : Fin 64, (byteView cipher.mem).read8 (atByte (s.regs.get .rsp) i.val) =
      ((batchStream schedule (counterRegisters s) mode 0)[i]).toBitVec) : CtrIterationPayload s out mode schedule := by
  refine ⟨?_, ?_⟩
  · intro i within off
    rw [writes.1 i within, show (byteView cipher.mem).read8 (atByte (copySource s) i) = _ from frame _ off]
    exact congrArg (_ ^^^ ·) (stream ⟨i, lt_of_lt_of_le within (Nat.min_le_left ..)⟩)
  · intro p off apart
    refine (writes.2 p apart).trans ?_
    change some ((none : Option Arm64.Perm), cipher.mem.read p) = some (none, s.mem.read p)
    rw [frame p off]

set_option maxRecDepth 8192 in
theorem ctr_iteration_payload (base : Val) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule)
    (effect : CtrIterationResult base s mode) (keys : CtrIterationKeys s mode schedule) :
    CtrIterationPayload s (runCtrIteration s mode) mode schedule :=
  ctr_payload_from_frame s (ctrCipherBatch s mode) (runCtrIteration s mode) mode schedule effect.writes
    (fun p off => effect.cipherFrame p off.buffer off.work) (ctr_batch_stream_byte base s mode schedule effect keys)

end Crypto.AES128CTR.X86_64
