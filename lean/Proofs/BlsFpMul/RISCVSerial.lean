import Proofs.BlsFpMul.RISCVLoop
import Proofs.BlsFpMul.RISCVReturn
import Proofs.KzgFrSub.Limbs

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsFpNeg (Words subLimbs modulus modulusWords modulusWords_value)
open Crypto.Kzg.FrMul (pack pack_append)
open Crypto.Kzg.FrMul.RISCV64 (savedMemory saveRegs savedStack)

def offsets : List Addr := [0#64, 8#64, 16#64, 24#64, 32#64, 40#64]
def poolAddress (s : CPU) : Addr := s.pc + BitVec.ofNat 64 riscvModulusOffset

structure Inputs (s : CPU) : Prop where
  pool : readLimbs (savedMemory s) (poolAddress s) = modulusWords
  inverse : (savedMemory s).read64 (poolAddress s + 48#64) = BitVec.ofNat 64 negInverse
  right : (readLimbs (savedMemory s) (s.reg 12)).value < modulus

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

theorem round_result (s : CPU) (slots : Inputs s) :
    let ready := execute entry s
    let out := execute (roundSequence offsets) ready
    ∃ value : Nat, (accumLimbs out).value = value ∧ value < 2 * modulus ∧ out.reg 9 = 0#64 ∧
      out.reg 23 = poolAddress s ∧ out.reg 10 = s.reg 10 ∧ out.reg 2 = savedStack s ∧ out.reg 1 = s.reg 1 ∧
      out.mem = savedMemory s ∧
      value = (readDigits ready offsets).foldl (step (readLimbs (savedMemory s) (s.reg 11)).value) 0 := by
  let ready := execute entry s
  let out := execute (roundSequence offsets) ready
  have init : EntryFrame s ready := entry_effect s
  have inverse : constantWord ready 48 = BitVec.ofNat 64 negInverse := by
    rw [constantWord, init.memory, init.table]
    exact slots.inverse
  have pool : pack (constantsWords ready) = modulus := by
    rw [pack_constants, init.memory, init.table, ← poolAddress, slots.pool, modulusWords_value]
  have before : accumulation ready [] := init.clear
  obtain ⟨computed, frame⟩ := rounds_numeric ready offsets [] (by simp) inverse pool before
  let a := (readLimbs (savedMemory s) (s.reg 11)).value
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

def reduceCode : List Op := subtractCode ++ selectCode

private theorem reduction_effect (s : CPU) (high : s.reg 9 = 0#64)
    (constant : readLimbs s.mem (s.reg 23) = modulusWords) :
    let out := execute reduceCode s
    accumLimbs out = reduceOnce (accumLimbs s) ∧
      out.mem = s.mem ∧ out.reg 2 = s.reg 2 ∧ out.reg 10 = s.reg 10 := by
  let diff := execute subtractCode s
  let result := subLimbs (accumLimbs s) (readLimbs s.mem (s.reg 23))
  obtain ⟨words, flag, value, ninth, stack, output, memory⟩ := subtract_effect s
  have clear : diff.reg 9#5 = 0#64 := ninth.trans high
  obtain ⟨selection, stack', output', memory'⟩ := select_effect diff result.2 clear flag
  change accumLimbs (execute reduceCode s) = _ ∧ _
  rw [reduceCode, execute_append]
  refine ⟨?_, memory'.trans memory, stack'.trans stack, output'.trans output⟩
  rw [selection, value, words]
  simp only [reduceOnce, result, constant]

private theorem keeps_link (ops : List Op) (s : CPU)
    (noLink : ops.all (fun op => !(op.target == some 1#5)) = true) :
    (execute ops s).reg 1 = s.reg 1 := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at noLink
    exact (ih (op.step s) noLink.2).trans (op.keeps_register s 1 noLink.1)

private theorem program_shape : code = (((entry ++ roundSequence offsets) ++ reduceCode) ++ storeCode) ++ restoreCode := by
  decide +kernel

structure SerialResult (s out : CPU) (answer : Words) : Prop where
  memory : out.mem = writeLimbs (savedMemory s) (s.reg 10) answer
  refer : answer.value = referenceValue (readLimbs (savedMemory s) (s.reg 11)).value
    (readLimbs (savedMemory s) (s.reg 12)).value
  pc : out.pc = s.reg 1 &&& ~~~(1 : Addr)
  stack : out.reg 2 = s.reg 2
  link : out.reg 1 = s.reg 1
  restored : ∀ slot ∈ saveRegs.zipIdx,
    out.reg slot.1 = out.mem.read64 (savedStack s + BitVec.ofNat 64 (8 * slot.2))

attribute [local irreducible] execute

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem serial_effect (s : CPU) (slots : Inputs s) : ∃ answer, SerialResult s (execute code s) answer := by
  let ready := execute entry s
  let wide := execute (roundSequence offsets) ready
  let reduced := execute reduceCode wide
  let stored := execute storeCode reduced
  let out := execute restoreCode stored
  obtain ⟨value, limbValue, _, high, pool, pointer, stack, link, mem, numerical⟩ := round_result s slots
  have body := reduction_effect wide high (by rw [mem, pool]; exact slots.pool)
  let answer := reduceOnce (accumLimbs wide)
  have reduction : accumLimbs reduced = answer := by
    change accumLimbs reduced = _
    exact body.1
  have storedEffect := store_effect reduced
  have storedPointer : reduced.reg 10 = s.reg 10 := body.2.2.2.trans pointer
  have memRed : reduced.mem = savedMemory s := body.2.1.trans mem
  have saved : stored.mem = writeLimbs (savedMemory s) (s.reg 10) answer := by
    change stored.mem = _
    rw [show stored.mem = _ from storedEffect.memory, memRed, storedPointer, reduction]
  have storedSP : stored.reg 2 = savedStack s := by
    have registers : stored.regs = reduced.regs := storedEffect.registers
    have same : stored.reg 2 = reduced.reg 2 := by unfold CPU.reg; rw [registers]
    exact same.trans (body.2.2.1.trans stack)
  have storedLink : stored.reg 1 = s.reg 1 :=
    (keeps_link storeCode reduced (by decide +kernel)).trans ((keeps_link reduceCode wide (by decide +kernel)).trans link)
  have restored := restore_effect stored
  have run : execute code s = out := by
    rw [program_shape, execute_append, execute_append, execute_append, execute_append]
  let left := (readLimbs (savedMemory s) (s.reg 11)).value
  let digits := readDigits ready offsets
  have digitsValue : encoded digits = (readLimbs (savedMemory s) (s.reg 12)).value := by
    have init : EntryFrame s ready := entry_effect s
    rw [show digits = _ from digit_words ready]
    change encoded ((limbs (readLimbs ready.mem (ready.reg 12))).map BitVec.toNat) = _
    rw [encoded_limbs, init.memory, init.right]
  have digitsBound : encoded digits < modulus := by rw [digitsValue]; exact slots.right
  have result : answer.value = referenceValue left (readLimbs (savedMemory s) (s.reg 12)).value := by
    change (reduceOnce _).value = _
    rw [reduceOnce_value, limbValue, numerical, ← digitsValue]
    exact reduce left digits rfl (readLimbs _ _).value_lt digitsBound
  rw [run]
  refine ⟨answer, ⟨restored.memory.trans saved, result, ?_, ?_, restored.link.trans storedLink, ?_⟩⟩
  · exact restored.pc.trans (congrArg (fun address => address &&& ~~~(1 : Addr)) storedLink)
  · rw [restored.stack, storedSP]
    have release (p : Addr) : (p - 80#64) + 80#64 = p := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -(80#64) + 80#64 = 0#64 by decide +kernel, BitVec.add_zero]
    exact release (s.reg 2#5)
  · intro slot member
    rw [restored.restore slot member, storedSP, restored.memory]

end Crypto.BlsFpMul.RISCV64
