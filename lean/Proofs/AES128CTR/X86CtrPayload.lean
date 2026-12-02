import Proofs.AES128CTR.X86CtrMemory
import Proofs.AES128CTR.ARM64CTRFrame

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.AES128CTR.ARM64 (target_suffix_outside completed_succ repeat_add)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.ChaCha20 (atByte atByte_add atByte_delta)
open Crypto.Reference (AES128Schedule CTRIncrement aes128CtrXor)

structure CtrPayloadSeparation (s : Cpu) : Prop where
  sourceStack : ∀ i < ctrRemaining s, OutsideCtrBatch s (atByte (copySource s) i)
  targetStack : ∀ i < ctrRemaining s, OutsideCtrBatch s (atByte (copyTarget s) i)
  sourceTarget : ∀ i < ctrRemaining s, ctrRemaining s ≤ (atByte (copySource s) i - copyTarget s).toNat

private theorem earlier_target (dst : BitVec 64) (i n k : Nat) (first : i < n) (fits : n + k < 2 ^ 64) :
    k ≤ (atByte dst i - atByte dst n).toNat := by
  unfold atByte
  rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stream_suffix (s prior : Cpu) (schedule : AES128Schedule) (n : Nat) (j : Fin 64) (mode : CTRIncrement)
    (counter : counterRegisters prior = Nat.repeat (fun c => CounterWords.advance c mode) (4 * n) (counterRegisters s)) :
    ((batchStream schedule (counterRegisters prior) mode 0)[j.val]'j.isLt) =
      ((batchStream schedule (counterRegisters s) mode n)[j.val]'j.isLt) := by
  simp only [batchStream, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add, counterBlock, counter, repeat_add]

def CtrPayloadPrefix (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule) (n : Nat) (memory : Arm64.Memory) : Prop :=
    (∀ (i : Nat) (within : i < ctrCompleted s n),
      memory.read8 (atByte (copyTarget s) i) = (byteView s.mem).read8 (atByte (copySource s) i) ^^^
        ((batchStream schedule (counterRegisters s) mode (i / 64))[i % 64]'(by omega)).toBitVec) ∧
    (∀ p, OutsideCtrBatch s p → ctrCompleted s n ≤ (p - copyTarget s).toNat → memory.cells p = (byteView s.mem).cells p)

private theorem extend_payload (s prior : Cpu) (out : Arm64.Memory) (mode : CTRIncrement) (schedule : AES128Schedule) (n : Nat)
    (separate : CtrPayloadSeparation s) (previous : CtrPayloadPrefix s mode schedule n (byteView prior.mem))
    (count : ctrRemaining prior = ctrRemaining s - 64 * n) (active : ctrRemaining prior ≠ 0)
    (source : copySource prior = atByte (copySource s) (ctrCompleted s n))
    (target : copyTarget prior = atByte (copyTarget s) (ctrCompleted s n))
    (counter : counterRegisters prior = Nat.repeat (fun c => CounterWords.advance c mode) (4 * n) (counterRegisters s))
    (stack : prior.regs.get .rsp = s.regs.get .rsp)
    (current : ∀ (i : Nat) (within : i < min 64 (ctrRemaining prior)), OutsideCtrBatch prior (atByte (copySource prior) i) →
      out.read8 (atByte (copyTarget prior) i) = (byteView prior.mem).read8 (atByte (copySource prior) i) ^^^
        ((batchStream schedule (counterRegisters prior) mode 0)[i]'(lt_of_lt_of_le within (Nat.min_le_left ..))).toBitVec)
    (outside : ∀ p, OutsideCtrBatch prior p → min 64 (ctrRemaining prior) ≤ (p - copyTarget prior).toNat →
      out.cells p = (byteView prior.mem).cells p) : CtrPayloadPrefix s mode schedule (n + 1) out := by
  let src := copySource s
  let dst := copyTarget s
  obtain ⟨before, frame⟩ := previous
  have full : ctrCompleted s n = 64 * n := Nat.min_eq_right (by omega)
  let width := min 64 (ctrRemaining prior)
  have extent : ctrCompleted s (n + 1) = 64 * n + width := by
    change min (ctrRemaining s) (64 * (n + 1)) = 64 * n + min 64 (ctrRemaining prior)
    rw [completed_succ, show min (ctrRemaining s) (64 * n) = 64 * n from full, count]
  have withinInput : ctrCompleted s (n + 1) ≤ ctrRemaining s := Nat.min_le_left ..
  have bound : ctrRemaining s < 2 ^ 64 := (s.regs.get .r13).isLt
  have fits : 64 * n + width < 2 ^ 64 := by omega
  have source' : copySource prior = atByte src (64 * n) := by rw [source, full]
  have target' : copyTarget prior = atByte dst (64 * n) := by rw [target, full]
  refine ⟨?_, ?_⟩
  · intro i hi
    change out.read8 (atByte dst i) = _
    by_cases leading : i < 64 * n
    · have apart : width ≤ (atByte dst i - copyTarget prior).toNat := by
        rw [target']
        exact earlier_target dst i (64 * n) width leading fits
      have stackOutside : OutsideCtrBatch prior (atByte dst i) := (separate.targetStack i (by omega)).of_stack stack
      exact (read8_of_cell _ (outside _ stackOutside apart)).trans (before i (by omega))
    · let j := i - 64 * n
      have index : 64 * n + j = i := by dsimp [j]; omega
      have localBound : j < width := by omega
      have small : j < 64 := lt_of_lt_of_le localBound (Nat.min_le_left ..)
      have sourceStack : OutsideCtrBatch prior (atByte (copySource prior) j) := by
        rw [source', atByte_add, index]
        exact (separate.sourceStack i (by omega)).of_stack stack
      have bytes := current j localBound sourceStack
      change out.read8 _ = _ at bytes
      rw [source', target', atByte_add, atByte_add, index] at bytes
      have srcFrame := read8_of_cell (atByte src i)
        (frame _ (separate.sourceStack i (by omega)) (le_trans (Nat.min_le_left ..) (separate.sourceTarget i (by omega))))
      rw [srcFrame, stream_suffix s prior schedule n ⟨j, small⟩ mode counter] at bytes
      have batch : i / 64 = n := by omega
      have octet : i % 64 = j := by omega
      have indexEq : (⟨i % 64, by omega⟩ : Fin 64) = ⟨j, small⟩ := Fin.ext octet
      have byteEq := congrArg (fun lane : Fin 64 => ((batchStream schedule (counterRegisters s) mode n)[lane]).toBitVec) indexEq
      rw [batch]
      exact bytes.trans (congrArg (_ ^^^ ·) byteEq.symm)
  · intro p off away
    change ctrCompleted s (n + 1) ≤ (p - dst).toNat at away
    have suffix : width ≤ (p - copyTarget prior).toNat := by
      rw [target']
      exact target_suffix_outside dst p (64 * n) width fits (by omega)
    exact (outside p (off.of_stack stack) suffix).trans (frame p off (by rw [full]; change 64 * n ≤ (p - dst).toNat; omega))

structure CtrBatchesAccess (base : Val) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule) (n : Nat) : Prop where
  iteration : ∀ i < n, CtrIterationAccess base (runCtrBatches s mode i) mode
  keys : ∀ i < n, CtrIterationKeys (runCtrBatches s mode i) mode schedule

attribute [local irreducible] runCtrBatches runCtrIteration ctrStaged ctrCipherBatch

set_option maxRecDepth 8192 in
theorem ctr_batches_payload (base : Val) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule) (n : Nat)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x2c) (modeWord : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (access : CtrBatchesAccess base s mode schedule n) (separate : CtrPayloadSeparation s) :
    CtrPayloadPrefix s mode schedule n (byteView (runCtrBatches s mode n).mem) := by
  induction n with
  | zero =>
    rw [runCtrBatches]
    refine ⟨?_, fun _ _ _ => rfl⟩
    intro i within
    simp [ctrCompleted] at within
  | succ n ih =>
    let prior := runCtrBatches s mode n
    have earlier : CtrBatchesAccess base s mode schedule n :=
      ⟨fun i hi => access.iteration i (by omega), fun i hi => access.keys i (by omega)⟩
    have progress := ctr_batches_effect base s mode n live pc modeWord earlier.iteration
    have grants := access.iteration n (by omega)
    have active : ctrRemaining prior ≠ 0 := by
      intro empty
      apply grants.active
      apply BitVec.eq_of_toNat_eq
      exact empty
    have step := ctr_iteration_payload base prior mode schedule
      (ctr_iteration_effect base prior mode progress.live progress.pc grants) (access.keys n (by omega))
    rw [runCtrBatches]
    unfold CtrIterationPayload at step
    generalize runCtrIteration prior mode = out at step ⊢
    exact extend_payload s prior (byteView out.mem) mode schedule n separate (ih earlier) progress.count active
      progress.source progress.target progress.counter progress.stack step.1 step.2

theorem ctr_loop_payload_ref (base : Val) (s : Cpu) (mode : CTRIncrement) (schedule : AES128Schedule) (input : ByteArray)
    (live : s.ms = none) (pc : s.rip = ctrXorPC base 0x2c) (modeWord : s.mem.readSize .q (ctrModeAddress s) = ctrModeWord mode)
    (length : input.size = ctrRemaining s)
    (encoded : ∀ (i : Nat) (h : i < input.size), s.mem.read (atByte (copySource s) i) = input[i].toBitVec)
    (access : CtrBatchesAccess base s mode schedule (ctrBatches s)) (separate : CtrPayloadSeparation s) :
    let out := runCtrBatches s mode (ctrBatches s)
    ∀ (i : Nat) (h : i < input.size), out.mem.read (atByte (copyTarget s) i) =
      ((aes128CtrXor schedule (counterRegisters s).block input mode)[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec := by
  have exhausted : ctrCompleted s (ctrBatches s) = ctrRemaining s := by
    unfold ctrCompleted ctrBatches
    exact Nat.min_eq_left (by omega)
  have outputs := (ctr_batches_payload base s mode schedule (ctrBatches s) live pc modeWord access separate).1
  dsimp only
  intro i h
  have ref := congrArg UInt8.toBitVec (ctr_byte_batch schedule (counterRegisters s) mode input i h)
  rw [UInt8.toBitVec_xor] at ref
  rw [ref, ← encoded i h]
  exact outputs i (by rw [exhausted, ← length]; exact h)

end Crypto.AES128CTR.X86_64
