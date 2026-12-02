import Proofs.AES128CTR.ARM64CTRFrame

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.ChaCha20 (atByte atByte_add atByte_delta)
open Crypto.Reference (AES128Schedule aes128CtrXor)

structure CtrPayloadSeparation (s : Arm64.State) : Prop where
  sourceStack : ∀ i < remaining s, OutsideCtrBatch s (atByte (s.readReg64 .x20) i)
  targetStack : ∀ i < remaining s, OutsideCtrBatch s (atByte (s.readReg64 .x21) i)
  sourceTarget : ∀ i < remaining s, remaining s ≤ (atByte (s.readReg64 .x20) i - s.readReg64 .x21).toNat

private theorem earlier_target (dst : BitVec 64) (i n k : Nat) (first : i < n) (fits : n + k < 2 ^ 64) :
    k ≤ (atByte dst i - atByte dst n).toNat := by
  unfold atByte
  rw [← BitVec.sub_sub, BitVec.add_comm dst, BitVec.add_sub_cancel, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem stream_suffix (s prior : Arm64.State) (schedule : AES128Schedule) (n : Nat) (j : Fin 64)
    (mode : ctrMode prior = ctrMode s)
    (counter : counterRegisters prior = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) (4 * n) (counterRegisters s)) :
    ((batchStream schedule (counterRegisters prior) (ctrMode prior) 0)[j.val]'j.isLt) =
      ((batchStream schedule (counterRegisters s) (ctrMode s) n)[j.val]'j.isLt) := by
  simp only [batchStream, Vector.getElem_ofFn, Nat.mul_zero, Nat.zero_add, counterBlock, mode, counter, repeat_add]

def CtrPayloadPrefix (s : Arm64.State) (schedule : AES128Schedule) (n : Nat) (memory : Arm64.Memory) : Prop :=
    (∀ (i : Nat) (within : i < completed s n),
      memory.read8 (atByte (s.readReg64 .x21) i) = s.mem.read8 (atByte (s.readReg64 .x20) i) ^^^
        ((batchStream schedule (counterRegisters s) (ctrMode s) (i / 64))[i % 64]'(by omega)).toBitVec) ∧
    (∀ p, OutsideCtrBatch s p → completed s n ≤ (p - s.readReg64 .x21).toNat → memory.cells p = s.mem.cells p)

private theorem extend_payload (s prior : Arm64.State) (out : Arm64.Memory) (schedule : AES128Schedule) (n : Nat)
    (separate : CtrPayloadSeparation s) (previous : CtrPayloadPrefix s schedule n prior.mem)
    (count : remaining prior = remaining s - 64 * n) (active : remaining prior ≠ 0)
    (source : prior.readReg64 .x20 = atByte (s.readReg64 .x20) (completed s n))
    (target : prior.readReg64 .x21 = atByte (s.readReg64 .x21) (completed s n))
    (mode : ctrMode prior = ctrMode s)
    (counter : counterRegisters prior = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) (4 * n) (counterRegisters s))
    (stack : prior.sp = s.sp)
    (current : ∀ (i : Nat) (within : i < min 64 (remaining prior)), OutsideCtrBatch prior (atByte (prior.readReg64 .x20) i) →
      out.read8 (atByte (prior.readReg64 .x21) i) = prior.mem.read8 (atByte (prior.readReg64 .x20) i) ^^^
        ((batchStream schedule (counterRegisters prior) (ctrMode prior) 0)[i]'(lt_of_lt_of_le within (Nat.min_le_left ..))).toBitVec)
    (outside : ∀ p, OutsideCtrBatch prior p → min 64 (remaining prior) ≤ (p - prior.readReg64 .x21).toNat →
      out.cells p = prior.mem.cells p) : CtrPayloadPrefix s schedule (n + 1) out := by
  let src := s.readReg64 .x20
  let dst := s.readReg64 .x21
  obtain ⟨before, frame⟩ := previous
  have full : completed s n = 64 * n := Nat.min_eq_right (by omega)
  let width := min 64 (remaining prior)
  have extent : completed s (n + 1) = 64 * n + width := by
    change min (remaining s) (64 * (n + 1)) = 64 * n + min 64 (remaining prior)
    rw [completed_succ, show min (remaining s) (64 * n) = 64 * n from full, count]
  have withinInput : completed s (n + 1) ≤ remaining s := Nat.min_le_left ..
  have bound : remaining s < 2 ^ 64 := (s.readReg64 .x22).isLt
  have fits : 64 * n + width < 2 ^ 64 := by omega
  have source' : prior.readReg64 .x20 = atByte src (64 * n) := by rw [source, full]
  have target' : prior.readReg64 .x21 = atByte dst (64 * n) := by rw [target, full]
  refine ⟨?_, ?_⟩
  · intro i hi
    change out.read8 (atByte dst i) = _
    by_cases leading : i < 64 * n
    · have apart : width ≤ (atByte dst i - prior.readReg64 .x21).toNat := by
        rw [target']
        exact earlier_target dst i (64 * n) width leading fits
      have stackOutside : OutsideCtrBatch prior (atByte dst i) := (separate.targetStack i (by omega)).of_stack stack
      exact (read8_of_cell _ (outside _ stackOutside apart)).trans (before i (by omega))
    · let j := i - 64 * n
      have index : 64 * n + j = i := by dsimp [j]; omega
      have localBound : j < width := by omega
      have small : j < 64 := lt_of_lt_of_le localBound (Nat.min_le_left ..)
      have sourceStack : OutsideCtrBatch prior (atByte (prior.readReg64 .x20) j) := by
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
      have byteEq := congrArg (fun lane : Fin 64 => ((batchStream schedule (counterRegisters s) (ctrMode s) n)[lane]).toBitVec) indexEq
      rw [batch]
      exact bytes.trans (congrArg (_ ^^^ ·) byteEq.symm)
  · intro p off away
    change completed s (n + 1) ≤ (p - dst).toNat at away
    have suffix : width ≤ (p - prior.readReg64 .x21).toNat := by
      rw [target']
      exact target_suffix_outside dst p (64 * n) width fits (by omega)
    exact (outside p (off.of_stack stack) suffix).trans (frame p off (by rw [full]; change 64 * n ≤ (p - dst).toNat; omega))

attribute [local irreducible] runCtrBatches runCtrIteration

theorem ctr_batches_payload (s : Arm64.State) (schedule : AES128Schedule) (n : Nat)
    (access : CtrBatchesAccess s schedule n) (separate : CtrPayloadSeparation s) :
    CtrPayloadPrefix s schedule n (runCtrBatches s n).mem := by
  induction n with
  | zero =>
    rw [runCtrBatches]
    refine ⟨?_, fun _ _ _ => rfl⟩
    intro i within
    simp [completed] at within
  | succ n ih =>
    let prior := runCtrBatches s n
    have earlier : CtrBatchesAccess s schedule n :=
      ⟨fun i hi => access.iteration i (by omega), fun i hi => access.keys i (by omega)⟩
    obtain ⟨count, source, target, _, mode, counter, stack, _, _⟩ := ctr_batches_effect s n earlier.iteration
    have grants := access.iteration n (by omega)
    have active : remaining prior ≠ 0 := by
      intro empty
      apply grants.active
      apply BitVec.eq_of_toNat_eq
      exact empty
    have step := ctr_iteration_payload prior schedule grants (access.keys n (by omega))
    rw [runCtrBatches]
    exact extend_payload s prior (runCtrIteration prior).mem schedule n separate (ih earlier) count active
      source target mode counter stack step.1 step.2

theorem ctr_loop_payload_ref (s : Arm64.State) (schedule : AES128Schedule) (input : ByteArray)
    (length : input.size = remaining s)
    (encoded : ∀ (i : Nat) (h : i < input.size), s.mem.read8 (atByte (s.readReg64 .x20) i) = input[i].toBitVec)
    (access : CtrBatchesAccess s schedule (ctrBatches s)) (separate : CtrPayloadSeparation s) :
    let out := runCtrBatches s (ctrBatches s)
    ∀ (i : Nat) (h : i < input.size), out.mem.read8 (atByte (s.readReg64 .x21) i) =
      ((aes128CtrXor schedule (counterRegisters s).block input (ctrMode s))[i]'(by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec := by
  have exhausted : completed s (ctrBatches s) = remaining s := by
    unfold completed ctrBatches
    exact Nat.min_eq_left (by omega)
  have outputs := (ctr_batches_payload s schedule (ctrBatches s) access separate).1
  dsimp only
  intro i h
  have ref := congrArg UInt8.toBitVec (ctr_byte_batch schedule (counterRegisters s) (ctrMode s) input i h)
  rw [UInt8.toBitVec_xor] at ref
  rw [ref, ← encoded i h]
  exact outputs i (by rw [exhausted, ← length]; exact h)

end Crypto.AES128CTR.ARM64
