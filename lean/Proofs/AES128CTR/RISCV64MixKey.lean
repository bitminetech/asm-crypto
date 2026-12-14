import Proofs.AES128CTR.RISCV64MixColumns

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ARM64.Imported (region_store_delta write64_cells_outside)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def mixKeyReset : Op := scalar (.addi 5 0 0) 2

def keyLoopDataRegister (first : Bool) : Reg := if first then 18#5 else 10#5
def keyLoopKeyRegister (first : Bool) : Reg := if first then 9#5 else 11#5
private def keyLoopLimitRegister (first : Bool) : Reg := if first then 30#5 else 28#5

def mixKeyBody (first : Bool := false) : List Op :=
  [scalar (.add 6 (keyLoopDataRegister first) 5) 4, scalar (.load .double 7 6 0) 4,
   scalar (.add 28 (keyLoopKeyRegister first) 5) 4,
   scalar (.load .double 29 28 0) 4, scalar (.xor 7 7 29) 4, scalar (.store .double 7 6 0) 4]

def mixKeyLatch (first : Bool := false) : List Op :=
  [scalar (.addi 5 5 8) 2, scalar (.addi (keyLoopLimitRegister first) 0 64) 4,
    scalar (.branch .ltu 5 (keyLoopLimitRegister first) (-30#64)) 4]

set_option maxRecDepth 8192 in
theorem mix_key_code_bound :
    (mixInstructions.drop 1)[162]?.bind decodeChunk = some mixKeyReset ∧
    (((mixInstructions.drop 1).drop 163).take 9).mapM decodeChunk = some (mixKeyBody ++ mixKeyLatch) ∧
    encrypt4Instructions[20]?.bind decodeChunk = some mixKeyReset ∧
    ((encrypt4Instructions.drop 21).take 9).mapM decodeChunk = some (mixKeyBody true ++ mixKeyLatch true) := by
  decide +kernel

def mixKeyRegisters (r : Reg) : Prop := r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 28#5 ∧ r ≠ 29#5 ∧ r ≠ 30#5

def mixKeyDataAddress (s : CPU) (first : Bool) : BitVec 64 := s.reg (keyLoopDataRegister first) + s.reg 5#5
def mixKeySourceAddress (s : CPU) (first : Bool) : BitVec 64 := s.reg (keyLoopKeyRegister first) + s.reg 5#5

theorem mix_key_reset_effect (s : CPU) : mixKeyReset.step s = (s.advance 2).put 5#5 0#64 := rfl

private theorem mix_key_body_effect (s : CPU) (first : Bool) :
    let out := runDecoded (mixKeyBody first) s
    out.mem = s.mem.write64 (mixKeyDataAddress s first)
      (s.mem.read64 (mixKeyDataAddress s first) ^^^ s.mem.read64 (mixKeySourceAddress s first)) ∧
    out.reg 5#5 = s.reg 5#5 ∧ (∀ r, mixKeyRegisters r → out.reg r = s.reg r) ∧ out.pc = s.pc + 24#64 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases first <;> simp (config := {decide := true}) [mixKeyBody, keyLoopDataRegister, keyLoopKeyRegister, mixKeyDataAddress, mixKeySourceAddress, runDecoded, scalar, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.Width.store]
  · cases first <;> simp (config := {decide := true}) [mixKeyBody, keyLoopDataRegister, keyLoopKeyRegister, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step]
  · intro r keep
    by_cases zero : r = 0#5
    · subst r
      rfl
    · obtain ⟨_, b, c, d, e, _⟩ := keep
      simp [mixKeyBody, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, zero, b, c, d, e]
  · simp [mixKeyBody, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, BitVec.add_assoc]

private theorem mix_key_latch_effect (s : CPU) (first : Bool) (i : Fin 8) (count : s.reg 5#5 = BitVec.ofNat 64 (8 * i.val)) :
    let out := runDecoded (mixKeyLatch first) s
    out.reg 5#5 = BitVec.ofNat 64 (8 * (i.val + 1)) ∧ out.mem = s.mem ∧
    (∀ r, mixKeyRegisters r → out.reg r = s.reg r) ∧
    out.pc = s.pc + (if i.val + 1 < 8 then -24#64 else 10#64) := by
  let value := BitVec.ofNat 64 (8 * (i.val + 1))
  let update := (s.advance 2).put 5#5 value
  let prepared := (update.advance 4).put (keyLoopLimitRegister first) 64#64
  have stepIndex : value = s.reg 5#5 + 8#64 := by
    rw [count]
    simp only [value, Nat.mul_succ, BitVec.ofNat_add]
  have body : runDecoded (mixKeyLatch first) s = (scalar (.branch .ltu 5 (keyLoopLimitRegister first) (-30#64)) 4).step prepared := by
    unfold mixKeyLatch
    dsimp only [prepared, update]
    rw [stepIndex]
    rfl
  have counter : prepared.reg 5#5 = value := by
    cases first <;> simp (config := {decide := true}) [prepared, update, keyLoopLimitRegister, Crypto.RISCV64.reg_put]
  have limit : prepared.reg (keyLoopLimitRegister first) = 64#64 := by
    cases first <;> simp (config := {decide := true}) [prepared, keyLoopLimitRegister, Crypto.RISCV64.reg_put]
  have compare : BitVec.ult value 64#64 = decide (i.val + 1 < 8) := by fin_cases i <;> decide +kernel
  have finish : runDecoded (mixKeyLatch first) s = {prepared with
      pc := s.pc + (if i.val + 1 < 8 then -24#64 else 10#64)} := by
    rw [body]
    change (if BitVec.ult (prepared.reg 5#5) (prepared.reg (keyLoopLimitRegister first)) then
      {prepared with pc := prepared.pc + (-30#64)} else prepared.advance 4) = _
    rw [counter, limit, compare]
    have cursor : prepared.pc = s.pc + 6#64 := by
      change s.pc + 2#64 + 4#64 = _
      simp [BitVec.add_assoc]
    by_cases more : i.val + 1 < 8 <;> simp [more, cursor, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]
  dsimp only
  rw [finish]
  refine ⟨counter, rfl, ?_, rfl⟩
  intro r keep
  change prepared.reg r = _
  by_cases zero : r = 0#5
  · subst r
    rfl
  · have apart : r ≠ keyLoopLimitRegister first := by
      cases first
      · exact keep.2.2.2.1
      · exact keep.2.2.2.2.2
    simp [prepared, update, Crypto.RISCV64.reg_put, zero, keep.1, apart]

def runMixKeyCycle (s : CPU) (first : Bool := false) : CPU := runDecoded (mixKeyLatch first) (runDecoded (mixKeyBody first) s)

theorem mix_key_cycle_effect (s : CPU) (first : Bool) (i : Fin 8) (count : s.reg 5#5 = BitVec.ofNat 64 (8 * i.val)) :
    let out := runMixKeyCycle s first
    out.mem = s.mem.write64 (mixLaneAddress (s.reg (keyLoopDataRegister first)) i) (xorPlanes (mixPlanes s (keyLoopDataRegister first)) (mixPlanes s (keyLoopKeyRegister first)) i) ∧
    out.reg 5#5 = BitVec.ofNat 64 (8 * (i.val + 1)) ∧
    (∀ r, mixKeyRegisters r → out.reg r = s.reg r) ∧ out.pc = s.pc + (if i.val + 1 < 8 then 0#64 else 34#64) := by
  obtain ⟨mem, index, keep, cursor⟩ := mix_key_body_effect s first
  obtain ⟨next, kept, regs, pc⟩ := mix_key_latch_effect (runDecoded (mixKeyBody first) s) first i (index.trans count)
  refine ⟨?_, next, fun r safe => (regs r safe).trans (keep r safe), ?_⟩
  · change (runDecoded (mixKeyLatch first) (runDecoded (mixKeyBody first) s)).mem = _
    rw [kept, mem]
    simp only [mixKeyDataAddress, mixKeySourceAddress, mixLaneAddress, mixPlanes, xorPlanes, count]
  · change (runDecoded (mixKeyLatch first) (runDecoded (mixKeyBody first) s)).pc = _
    rw [pc, cursor]
    by_cases more : i.val + 1 < 8 <;> simp [more, BitVec.add_assoc]

def runKeyLoop (s : CPU) (first : Bool) : Nat → CPU
  | 0 => s
  | n + 1 => runMixKeyCycle (runKeyLoop s first n) first

def runMixKey (s : CPU) (n : Nat) : CPU := runKeyLoop s false n

def MixKeySeparation (s : CPU) (first : Bool := false) : Prop :=
  ∀ i j : Fin 8, 64 ≤ (mixLaneAddress (s.reg (keyLoopKeyRegister first)) i + BitVec.ofNat 64 j.val - s.reg (keyLoopDataRegister first)).toNat

structure MixKeyProgress (s out : CPU) (n : Nat) (first : Bool := false) : Prop where
  data : ∀ i : Fin 8, mixPlanes out (keyLoopDataRegister first) i =
    if i.val < n then xorPlanes (mixPlanes s (keyLoopDataRegister first)) (mixPlanes s (keyLoopKeyRegister first)) i else mixPlanes s (keyLoopDataRegister first) i
  index : out.reg 5#5 = BitVec.ofNat 64 (8 * n)
  regs : ∀ r, mixKeyRegisters r → out.reg r = s.reg r
  pc : out.pc = s.pc + (if n < 8 then 0#64 else 34#64)
  outside : ∀ p, 64 ≤ (p - s.reg (keyLoopDataRegister first)).toNat → out.mem.cells p = s.mem.cells p

attribute [local irreducible] runMixKeyCycle

theorem key_loop_effect (s : CPU) (first : Bool) (n : Nat) (bound : n ≤ 8) (initial : s.reg 5#5 = 0#64)
    (apart : MixKeySeparation s first) : MixKeyProgress s (runKeyLoop s first n) n first := by
  induction n with
  | zero =>
    exact ⟨fun _ => rfl, initial, fun _ _ => rfl, (BitVec.add_zero _).symm, fun _ _ => rfl⟩
  | succ n ih =>
    let before := runKeyLoop s first n
    let i : Fin 8 := ⟨n, by omega⟩
    have prev := ih (by omega)
    have keyAddress : before.reg (keyLoopKeyRegister first) = s.reg (keyLoopKeyRegister first) := prev.regs _ (by cases first <;> unfold mixKeyRegisters <;> decide)
    have dataAddress : before.reg (keyLoopDataRegister first) = s.reg (keyLoopDataRegister first) := prev.regs _ (by cases first <;> unfold mixKeyRegisters <;> decide)
    have key : mixPlanes before (keyLoopKeyRegister first) i = mixPlanes s (keyLoopKeyRegister first) i := by
      unfold mixPlanes
      rw [keyAddress]
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      exact prev.outside _ (apart i j)
    have current : mixPlanes before (keyLoopDataRegister first) i = mixPlanes s (keyLoopDataRegister first) i := by
      rw [prev.data i, if_neg (Nat.lt_irrefl n)]
    obtain ⟨mem, index, regs, pc⟩ := mix_key_cycle_effect before first i prev.index
    have outputAddress : (runMixKeyCycle before first).reg (keyLoopDataRegister first) = before.reg (keyLoopDataRegister first) :=
      regs _ (by cases first <;> unfold mixKeyRegisters <;> decide)
    refine ⟨?_, index, fun r keep => (regs r keep).trans (prev.regs r keep), ?_, ?_⟩
    · intro j
      change mixPlanes (runMixKeyCycle before first) (keyLoopDataRegister first) j = _
      unfold mixPlanes at *
      rw [outputAddress, mem, xorPlanes, current, key]
      by_cases same : j = i
      · subst j
        rw [if_pos (show i.val < n + 1 from Nat.lt_succ_self n), plane_written]
        rfl
      · have other : j.val ≠ n := fun eq => same (Fin.ext eq)
        rw [plane_other_lane _ _ _ _ _ same]
        change mixPlanes before (keyLoopDataRegister first) j = _
        rw [show mixPlanes before (keyLoopDataRegister first) j = _ from prev.data j]
        by_cases old : j.val < n
        · rw [if_pos old, if_pos (show j.val < n + 1 by omega)]
          rfl
        · rw [if_neg old, if_neg (show ¬j.val < n + 1 by omega)]
          rfl
    · change (runMixKeyCycle before first).pc = _
      rw [pc, prev.pc, if_pos (show n < 8 by omega), BitVec.add_zero]
    · intro p outside
      change (runMixKeyCycle before first).mem.cells p = _
      have far : 8 ≤ (p - mixLaneAddress (before.reg (keyLoopDataRegister first)) i).toNat := by
        rw [dataAddress]
        exact region_store_delta _ _ _ _ _ (by have := i.isLt; omega) outside
      rw [mem, write64_cells_outside _ _ _ _ far]
      exact prev.outside p outside

theorem mix_key_effect (s : CPU) (n : Nat) (bound : n ≤ 8) (initial : s.reg 5#5 = 0#64)
    (apart : MixKeySeparation s) : MixKeyProgress s (runMixKey s n) n :=
  key_loop_effect s false n bound initial apart

end Crypto.AES128CTR.RISCV64
