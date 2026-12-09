import Proofs.BlsFpMul.RISCVStandardEntry
import Proofs.BlsFpMul.RISCVLoop
import Proofs.BlsFpMul.RISCVReturn
import Proofs.KzgFrSub.Limbs

namespace Crypto.BlsFpMul.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.BlsFpMul.RISCV64
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsFpNeg (Words subLimbs modulus modulusWords modulusWords_value)
open Crypto.Kzg.FrMul (pack pack_append)
open Crypto.Kzg.FrMul.RISCV64 (savedMemory saveRegs savedStack)

def offsets : List Addr := [0#64, 8#64, 16#64, 24#64, 32#64, 40#64]
def poolAddress (s : CPU) : Addr := s.pc + BitVec.ofNat 64 Standard.riscvModulusOffset

structure Inputs (s : CPU) : Prop where
  pool : readLimbs (savedMemory s) (poolAddress s) = modulusWords
  inverse : (savedMemory s).read64 (poolAddress s + 48#64) = BitVec.ofNat 64 negInverse
  right : (readLimbs (savedMemory s) (s.reg 11)).value < modulus

private theorem loadWords_value (m : Memory) (p : Addr) : pack (loadWords m p) = (readLimbs m p).value := by
  exact limbs_value (readLimbs m p)

private theorem pack_constants (s : CPU) :
    pack (constantsWords s) = (readLimbs s.mem (s.reg 23)).value := by
  have zero (a : Addr) : a + (0 : Addr) = a := BitVec.add_zero a
  simpa only [constantsWords, constantWord, loadWords, zero] using loadWords_value s.mem (s.reg 23)

private theorem shifted_shape (s : CPU) : shiftedWords s = limbs (accumLimbs s) ++ [s.reg 9] := rfl

private theorem packed (s : CPU) : pack (shiftedWords s) = (accumLimbs s).value + radix * (s.reg 9).toNat := by
  rw [shifted_shape, pack_append, limbs_value]
  simp only [limbs, List.length_cons, List.length_nil, pack, Nat.mul_zero, Nat.add_zero]

private theorem digit_words (s : CPU) :
    readDigits s offsets = (loadWords s.mem (s.reg 12)).map BitVec.toNat := by
  simp only [readDigits, digit, offsets, loadWords, List.map_cons, List.map_nil, BitVec.add_zero]

attribute [local irreducible] execute

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem round_result (s : CPU) (slots : Inputs s) :
    let ready := execute stagedEntry s
    let out := execute (roundSequence offsets) ready
    ∃ value : Nat, (accumLimbs out).value = value ∧ value < 2 * modulus ∧ out.reg 9 = 0#64 ∧
      out.reg 23 = poolAddress s ∧ out.reg 10 = s.reg 12 ∧ out.reg 2 = savedStack s ∧ out.reg 1 = s.reg 1 ∧
      out.mem = savedMemory s ∧
      value = (readDigits ready offsets).foldl (step (readLimbs (savedMemory s) (s.reg 10)).value) 0 := by
  let ready := execute stagedEntry s
  let out := execute (roundSequence offsets) ready
  have init : EntryFrame s ready := entry_effect s
  have inverse : constantWord ready 48 = BitVec.ofNat 64 negInverse := by
    rw [constantWord, init.memory, init.table]
    exact slots.inverse
  have pool : pack (constantsWords ready) = modulus := by
    rw [pack_constants, init.memory, init.table, ← poolAddress, slots.pool, modulusWords_value]
  have before : accumulation ready [] := init.clear
  obtain ⟨computed, frame⟩ := rounds_numeric ready offsets [] (by simp) inverse pool before
  let a := (readLimbs (savedMemory s) (s.reg 10)).value
  let digits := readDigits ready offsets
  let value := digits.foldl (step a) 0
  have left : pack (inputWords out) = a := by
    have reg (r : Reg) (keep : r ∈ roundSaved) : out.reg r = ready.reg r := frame.registers r keep
    have same : inputWords out = inputWords ready := by
      simp only [inputWords, reg 13 (by decide), reg 14 (by decide), reg 15 (by decide), reg 16 (by decide),
        reg 17 (by decide), reg 8 (by decide)]
    rw [same, init.left, loadWords_value]
  have numerical : pack (shiftedWords out) = value := by
    change pack (shiftedWords out) = ([] ++ digits).foldl (step (pack (inputWords out))) 0 at computed
    rw [left, List.nil_append] at computed
    exact computed
  have digits_bound : encoded digits < modulus := by
    rw [show digits = _ from digit_words ready]
    change encoded ((limbs (readLimbs ready.mem (ready.reg 12))).map BitVec.toNat) < _
    rw [encoded_limbs, init.memory, init.right]
    exact slots.right
  have bound : value < 2 * modulus := accumulation_reduced_bound a digits rfl
    (readLimbs _ _).value_lt digits_bound
  have high := final_high_zero (accumLimbs out) (out.reg 9) (by rwa [← shifted_shape, numerical])
  have low : (accumLimbs out).value = value := by
    rw [packed, high] at numerical
    simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero] using numerical
  exact ⟨value, low, bound, high, (frame.registers 23 (by decide)).trans init.table,
    (frame.registers 10 (by decide)).trans init.output, (frame.registers 2 (by decide)).trans init.stack,
    (frame.registers 1 (by decide)).trans init.link, frame.memory.trans init.memory, rfl⟩


end Crypto.BlsFpMul.RISCV64.StandardCall
