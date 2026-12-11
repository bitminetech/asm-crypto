import Proofs.KzgFrMul.RISCVLoop
import Proofs.KzgFrMul.RISCVReturn
import Proofs.KzgFrSub.Limbs

namespace Crypto.Kzg.FrMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.Kzg.FrSub (modulus modulusWords modulus_words_value)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open EthLib.Base.ByteOrder (ofLE toLE)

def offsets : List Addr := [0#64, 8#64, 16#64, 24#64]
def poolAddress (s : CPU) : Addr := s.pc + BitVec.ofNat 64 riscvModulusOffset

structure Inputs (s : CPU) : Prop where
  pool : readLimbs (savedMemory s) (poolAddress s) = modulusWords
  inverse : (savedMemory s).read64 (poolAddress s + 32#64) = BitVec.ofNat 64 negInverse
  right : (readLimbs (savedMemory s) (s.reg 11)).value < modulus

private theorem loadWords_value (m : Memory) (p : Addr) : pack (loadWords m p) = (readLimbs m p).value := by
  simp only [loadWords, readLimbs, pack, Words.value, Nat.mul_zero, Nat.add_zero]
  ring

private theorem pack_constants (s : CPU) :
    pack (constantsWords s) = (readLimbs s.mem (s.reg 23)).value := by
  have zero (a : Addr) : a + (0 : Addr) = a := BitVec.add_zero a
  simpa only [constantsWords, constantWord, loadWords, zero] using loadWords_value s.mem (s.reg 23)

private theorem packed (s : CPU) : pack (shiftedWords s) = (accumLimbs s).value + radix * (s.reg 9).toNat := by
  simp only [shiftedWords, accumulatorWords, accumLimbs, List.cons_append, List.nil_append,
    pack, Words.value, Nat.mul_zero, Nat.add_zero]
  ring

private theorem zero_high (s : CPU) (fits : pack (shiftedWords s) < radix) : s.reg 9 = 0#64 := by
  rw [packed] at fits
  apply BitVec.eq_of_toNat_eq
  change (s.reg 9).toNat = 0
  by_contra nonzero
  have bound := Nat.mul_le_mul_left radix (show 1 ≤ (s.reg 9).toNat by omega)
  simp only [Nat.mul_one] at bound
  omega

private theorem digit_words (s : CPU) :
    readDigits s offsets = (loadWords s.mem (s.reg 11)).map BitVec.toNat := by
  simp only [readDigits, digit, offsets, loadWords, List.map_cons, List.map_nil, BitVec.add_zero]

theorem round_result (s : CPU) (slots : Inputs s) :
    let ready := execute entry s
    let out := execute (roundSequence offsets) ready
    ∃ value : Nat, (accumLimbs out).value = value ∧ value < 2 * modulus ∧ out.reg 9 = 0#64 ∧
      out.reg 23 = poolAddress s ∧ out.reg 12 = s.reg 12 ∧ out.reg 2 = savedStack s ∧ out.reg 1 = s.reg 1 ∧
      out.mem = savedMemory s ∧
      value = (readDigits ready offsets).foldl (step (readLimbs (savedMemory s) (s.reg 10)).value) 0 := by
  let ready := execute entry s
  let out := execute (roundSequence offsets) ready
  have init : EntryFrame s ready := entry_effect s
  have inverse : constantWord ready 32 = BitVec.ofNat 64 negInverse := by
    rw [constantWord, init.memory, init.table]
    exact slots.inverse
  have pool : pack (constantsWords ready) = modulus := by
    rw [pack_constants, init.memory, init.table, ← poolAddress, slots.pool, modulus_words_value]
  have before : accumulation ready [] := init.clear
  obtain ⟨computed, frame⟩ := rounds_numeric ready offsets [] (by simp) inverse pool before
  let a := (readLimbs (savedMemory s) (s.reg 10)).value
  let digits := readDigits ready offsets
  let value := digits.foldl (step a) 0
  have left : pack (inputWords out) = a := by
    have reg (r : Reg) (keep : r ∈ roundSaved) : out.reg r = ready.reg r := frame.registers r keep
    have same : inputWords out = inputWords ready := by
      simp only [inputWords, reg 13 (by decide), reg 14 (by decide), reg 15 (by decide), reg 16 (by decide)]
    rw [same, init.left, loadWords_value]
  have numerical : pack (shiftedWords out) = value := by
    change pack (shiftedWords out) = ([] ++ digits).foldl (step (pack (inputWords out))) 0 at computed
    rw [left, List.nil_append] at computed
    exact computed
  have digits_bound : encoded digits < modulus := by
    rw [show digits = _ from digit_words ready, ← pack_eq_encoded, loadWords_value, init.memory, init.right]
    exact slots.right
  have bound : value < 2 * modulus := accumulation_reduced_bound a digits rfl
    (readLimbs _ _).value_lt digits_bound
  have fits : pack (shiftedWords out) < radix := by
    rw [numerical]
    exact bound.trans (by decide +kernel)
  have high := zero_high out fits
  have low : (accumLimbs out).value = value := by
    rw [packed, high] at numerical
    simpa only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.add_zero] using numerical
  exact ⟨value, low, bound, high, (frame.registers 23 (by decide)).trans init.table,
    (frame.registers 12 (by decide)).trans init.output, (frame.registers 2 (by decide)).trans init.stack,
    (frame.registers 1 (by decide)).trans init.link, frame.memory.trans init.memory, rfl⟩

private theorem execute_append (first rest : List Op) (s : CPU) :
    execute (first ++ rest) s = execute rest (execute first s) := by
  simp only [execute, List.foldl_append]

def reduceCode : List Op := subtractCode ++ selectCode

private theorem reduction_effect (s : CPU) (high : s.reg 9 = 0#64) :
    let out := execute reduceCode s
    accumLimbs out = reduceOnce (accumLimbs s) (readLimbs s.mem (s.reg 23)) ∧
      out.mem = s.mem ∧ out.reg 2 = s.reg 2 ∧ out.reg 12 = s.reg 12 := by
  let diff := execute subtractCode s
  let result := subLimbs (accumLimbs s) (readLimbs s.mem (s.reg 23))
  obtain ⟨words, flag, value, ninth, stack, output, memory⟩ := subtract_effect s
  have clear : diff.reg 9#5 = 0#64 := ninth.trans high
  obtain ⟨selection, stack', output', memory'⟩ := select_effect diff result.2 clear flag
  change accumLimbs (execute reduceCode s) = _ ∧ _
  rw [reduceCode, execute_append]
  refine ⟨?_, memory'.trans memory, stack'.trans stack, output'.trans output⟩
  change _ = (if result.2 then accumLimbs s else result.1)
  rw [selection, value, words]

private theorem keeps_link (ops : List Op) (s : CPU)
    (noLink : ops.all (fun op => !(op.target == some 1#5)) = true) :
    (execute ops s).reg 1 = s.reg 1 := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at noLink
    exact (ih (op.step s) noLink.2).trans (op.keeps_register s 1 noLink.1)

private theorem program_shape : program = (((entry ++ roundSequence offsets) ++ reduceCode) ++ storeCode) ++ mulRestoreCode := by
  decide +kernel

structure SerialResult (s out : CPU) (answer : Words) : Prop where
  memory : out.mem = writeLimbs (savedMemory s) (s.reg 12) answer
  refer : answer.value = referenceValue (readLimbs (savedMemory s) (s.reg 10)).value
    (readLimbs (savedMemory s) (s.reg 11)).value
  pc : out.pc = s.reg 1 &&& ~~~(1 : Addr)
  stack : out.reg 2 = s.reg 2
  link : out.reg 1 = s.reg 1
  status : out.reg 10 = 0
  restored : ∀ slot ∈ saveRegs.zipIdx, slot.1 ≠ 8 →
    out.reg slot.1 = out.mem.read64 (savedStack s + BitVec.ofNat 64 (8 * slot.2))

attribute [local irreducible] execute

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem serial_effect (s : CPU) (slots : Inputs s) : ∃ answer, SerialResult s (execute program s) answer := by
  let ready := execute entry s
  let wide := execute (roundSequence offsets) ready
  let reduced := execute reduceCode wide
  let stored := execute storeCode reduced
  let out := execute mulRestoreCode stored
  obtain ⟨value, limbs, _, high, pool, pointer, stack, link, mem, numerical⟩ := round_result s slots
  have body := reduction_effect wide high
  let answer := reduceOnce (accumLimbs wide) modulusWords
  have reduction : accumLimbs reduced = answer := by
    change accumLimbs reduced = _
    rw [body.1, mem, pool, slots.pool]
  have storedEffect := store_effect reduced
  have storedPointer : reduced.reg 12 = s.reg 12 := body.2.2.2.trans pointer
  have memRed : reduced.mem = savedMemory s := body.2.1.trans mem
  have saved : stored.mem = writeLimbs (savedMemory s) (s.reg 12) answer := by
    change stored.mem = _
    rw [show stored.mem = _ from storedEffect.memory, memRed, storedPointer, reduction]
  have storedSP : stored.reg 2 = savedStack s := by
    have registers : stored.regs = reduced.regs := storedEffect.registers
    have same : stored.reg 2 = reduced.reg 2 := by unfold CPU.reg; rw [registers]
    exact same.trans (body.2.2.1.trans stack)
  have storedLink : stored.reg 1 = s.reg 1 :=
    (keeps_link storeCode reduced (by decide +kernel)).trans ((keeps_link reduceCode wide (by decide +kernel)).trans link)
  have restored := mul_restore_effect stored
  have run : execute program s = out := by
    rw [program_shape, execute_append, execute_append, execute_append, execute_append]
  let left := (readLimbs (savedMemory s) (s.reg 10)).value
  let digits := readDigits ready offsets
  have digitsValue : encoded digits = (readLimbs (savedMemory s) (s.reg 11)).value := by
    have init : EntryFrame s ready := entry_effect s
    rw [show digits = _ from digit_words ready, ← pack_eq_encoded, loadWords_value, init.memory, init.right]
  have digitsBound : encoded digits < modulus := by rw [digitsValue]; exact slots.right
  have result : answer.value = referenceValue left (readLimbs (savedMemory s) (s.reg 11)).value := by
    change (reduceOnce _ _).value = _
    rw [reduceOnce_value, limbs, numerical, modulus_words_value, ← digitsValue]
    exact reduce left digits rfl (readLimbs _ _).value_lt digitsBound
  rw [run]
  refine ⟨answer, ⟨restored.memory.trans saved, result, ?_, ?_, restored.link.trans storedLink, restored.status, ?_⟩⟩
  · exact restored.pc.trans (congrArg (fun address => address &&& ~~~(1 : Addr)) storedLink)
  · rw [restored.stack, storedSP]
    have release (p : Addr) : (p - 80#64) + 80#64 = p := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -(80#64) + 80#64 = 0#64 by decide +kernel, BitVec.add_zero]
    exact release (s.reg 2#5)
  · intro slot member kept
    rw [restored.restore slot member kept, storedSP, restored.memory]

end Crypto.Kzg.FrMul.RISCV64
