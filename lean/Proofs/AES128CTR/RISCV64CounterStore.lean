import Proofs.AES128CTR.RISCV64CtrXorEntry

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def stageAddress (s : CPU) : BitVec 64 := s.reg 2#5 + s.reg 24#5
def stageAddressCode : Op := scalar (.add 5 2 24) 4

def storeCounterByte (src : Reg) (base i : Nat) : List Op :=
  [scalar (.srli 31 src (BitVec.ofNat 6 (8 * (7 - i)))) 4,
    scalar (.store .byte 31 5 (BitVec.ofNat 64 (base + i))) 4]

def storeCounterWord (src : Reg) (base : Nat) : List Op := (List.range 8).flatMap (storeCounterByte src base)

def storeCounterCode : List Op := [stageAddressCode] ++ storeCounterWord 22 0 ++ storeCounterWord 23 8

set_option maxRecDepth 8192 in
theorem ctr_store_code_bound :
    ((ctrXorInstructions.drop 65).take 33).mapM decodeChunk = some storeCounterCode := by
  decide +kernel

private theorem rev_byte (value : BitVec 64) (i : Fin 8) :
    (value >>> (BitVec.ofNat 6 (8 * (7 - i.val))).toNat).setWidth 8 =
      (Arm64.rev64 value).extractLsb' (8 * i.val) 8 := by
  rw [Crypto.ARM64.Imported.rev64_byte, BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem store_byte_effect (s : CPU) (src : Reg) (base i : Nat) :
    let shifted := s.reg src >>> (BitVec.ofNat 6 (8 * (7 - i))).toNat
    let out := runDecoded (storeCounterByte src base i) s
    out.mem = s.mem.write8 (s.reg 5#5 + BitVec.ofNat 64 (base + i)) (shifted.setWidth 8) ∧
    out.pc = s.pc + 8#64 ∧ (∀ r : Reg, r ≠ 31#5 → out.reg r = s.reg r) := by
  let shifted := s.reg src >>> (BitVec.ofNat 6 (8 * (7 - i))).toNat
  let afterShift := (s.advance 4).put 31#5 shifted
  have shape : runDecoded (storeCounterByte src base i) s =
      (afterShift.advance 4).write (s.mem.write8 (afterShift.reg 5#5 + BitVec.ofNat 64 (base + i)) ((afterShift.reg 31#5).setWidth 8)) := rfl
  dsimp only
  rw [shape]
  refine ⟨?_, ?_, ?_⟩
  · simp (config := {decide := true}) [afterShift, shifted, Crypto.RISCV64.reg_put]
  · simp [afterShift, BitVec.add_assoc]
  · intro r keep
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero s).symm
    · simp [afterShift, Crypto.RISCV64.reg_put, zero, keep]

private def writeWordPrefix (m : Crypto.RISCV64.Memory) (dst value : BitVec 64) : Nat → Crypto.RISCV64.Memory
  | 0 => m
  | i + 1 => (writeWordPrefix m dst value i).write8 (dst + BitVec.ofNat 64 i) (value.extractLsb' (8 * i) 8)

attribute [local irreducible] runDecoded

private theorem counter_store_prefix (s : CPU) (src : Reg) (base n : Nat)
    (index : n ≤ 8) (keep : src ≠ 31#5) :
    let out := runDecoded ((List.range n).flatMap (storeCounterByte src base)) s
    out.mem = writeWordPrefix s.mem (s.reg 5#5 + BitVec.ofNat 64 base) (Arm64.rev64 (s.reg src)) n ∧
    out.pc = s.pc + BitVec.ofNat 64 (8 * n) ∧ (∀ r : Reg, r ≠ 31#5 → out.reg r = s.reg r) := by
  induction n with
  | zero =>
    have nil (t : CPU) : runDecoded [] t = t := by simp only [runDecoded, List.foldl_nil]
    simp [List.range_zero, List.flatMap_nil, nil, writeWordPrefix]
  | succ n ih =>
    let prior := runDecoded ((List.range n).flatMap (storeCounterByte src base)) s
    obtain ⟨mem, pc, regs⟩ := ih (by omega)
    obtain ⟨stored, after, final⟩ := store_byte_effect prior src base n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append]
    refine ⟨?_, ?_, fun r away => (final r away).trans (regs r away)⟩
    · change (runDecoded (storeCounterByte src base n) prior).mem = _
      rw [stored, show prior.mem = _ from mem, regs 5#5 (by decide), regs src keep, writeWordPrefix,
        BitVec.ofNat_add, BitVec.add_assoc]
      have byte := rev_byte (s.reg src) ⟨n, by omega⟩
      rw [show (s.reg src >>> (BitVec.ofNat 6 (8 * (7 - n))).toNat).setWidth 8 = _ from byte]
    · rw [after, show prior.pc = _ from pc, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]

theorem store_counter_word_effect (s : CPU) (src : Reg) (base : Nat) (keep : src ≠ 31#5) :
    let out := runDecoded (storeCounterWord src base) s
    out.mem = s.mem.write64 (s.reg 5#5 + BitVec.ofNat 64 base) (Arm64.rev64 (s.reg src)) ∧
    out.pc = s.pc + 64#64 ∧ (∀ r : Reg, r ≠ 31#5 → out.reg r = s.reg r) := by
  have result := counter_store_prefix s src base 8 (by decide) keep
  have bytes (m : Crypto.RISCV64.Memory) (a v : BitVec 64) : writeWordPrefix m a v 8 = m.write64 a v := rfl
  simpa only [storeCounterWord, bytes] using result

private theorem stage_address_effect (s : CPU) : stageAddressCode.step s = (s.advance 4).put 5#5 (stageAddress s) := rfl

set_option maxRecDepth 8192 in
theorem store_counter_effect (s : CPU) :
    let out := runDecoded storeCounterCode s
    out.mem = (s.mem.write64 (stageAddress s) (Arm64.rev64 (counterRegisters s).high)).write64
      (stageAddress s + 8#64) (Arm64.rev64 (counterRegisters s).low) ∧
    out.pc = s.pc + 132#64 ∧ (∀ r : Reg, r ≠ 5#5 → r ≠ 31#5 → out.reg r = s.reg r) := by
  let address := (s.advance 4).put 5#5 (stageAddress s)
  let high := runDecoded (storeCounterWord 22 0) address
  have code : runDecoded storeCounterCode s = runDecoded (storeCounterWord 23 8) high := by
    rw [storeCounterCode, run_append, run_append]
    have first : runDecoded [stageAddressCode] s = stageAddressCode.step s := by
      simp only [runDecoded, List.foldl_cons, List.foldl_nil]
    rw [first, stage_address_effect]
  obtain ⟨head, highPC, highRegs⟩ := store_counter_word_effect address 22 0 (by decide)
  obtain ⟨tail, lowPC, lowRegs⟩ := store_counter_word_effect high 23 8 (by decide)
  have original (r : Reg) (apart : r ≠ 5#5) : address.reg r = s.reg r := by
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [address, Crypto.RISCV64.reg_put, zero, apart]
  have dest : address.reg 5#5 = stageAddress s := by simp (config := {decide := true}) [address, Crypto.RISCV64.reg_put]
  dsimp only
  rw [code]
  refine ⟨?_, ?_, fun r a b => (lowRegs r b).trans ((highRegs r b).trans (original r a))⟩
  · rw [tail, show high.mem = _ from head, highRegs 5#5 (by decide),
      show high.reg (23 : Reg) = _ from highRegs 23 (by decide), dest, original 22 (by decide), original 23 (by decide)]
    simp [address, counterRegisters]
  · rw [lowPC, show high.pc = _ from highPC]
    simp [address, BitVec.add_assoc]

end Crypto.AES128CTR.RISCV64
