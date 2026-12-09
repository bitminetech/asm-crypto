import Proofs.BlsFpMul.RISCVStandardRounds
import Proofs.BlsFpMul.RISCVSerial

namespace Crypto.BlsFpMul.RISCV64.StandardCall
open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.BlsFpMul.RISCV64
open Crypto.BlsFpNeg (Words subLimbs modulus modulusWords modulusWords_value)
open Crypto.Kzg.FrMul (pack pack_append)
open Crypto.Kzg.FrMul.RISCV64 (savedMemory saveRegs savedStack)

private theorem digit_words (s : CPU) :
    readDigits s offsets = (loadWords s.mem (s.reg 12)).map BitVec.toNat := by
  simp only [readDigits, digit, offsets, loadWords, List.map_cons, List.map_nil, BitVec.add_zero]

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

private theorem keeps_status (ops : List Op) (s : CPU)
    (untouched : ops.all (fun op => !(op.target == some 10#5)) = true) :
    (execute ops s).reg 10 = s.reg 10 := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at untouched
    exact (ih (op.step s) untouched.2).trans (op.keeps_register s 10 untouched.1)

private theorem program_shape : stagedCode = (((( stagedEntry ++ roundSequence offsets) ++ reduceCode) ++ storeCode) ++ [scalar (.addi 10 0 0) 2]) ++ restoreCode := by
  decide +kernel

structure SerialResult (s out : CPU) (answer : Words) : Prop where
  memory : out.mem = writeLimbs (savedMemory s) (s.reg 12) answer
  refer : answer.value = referenceValue (readLimbs (savedMemory s) (s.reg 10)).value
    (readLimbs (savedMemory s) (s.reg 11)).value
  status : out.reg 10 = 0
  pc : out.pc = s.reg 1 &&& ~~~(1 : Addr)
  stack : out.reg 2 = s.reg 2
  link : out.reg 1 = s.reg 1
  restored : ∀ slot ∈ saveRegs.zipIdx,
    out.reg slot.1 = out.mem.read64 (savedStack s + BitVec.ofNat 64 (8 * slot.2))

attribute [local irreducible] execute

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6500000 in
theorem serial_effect (s : CPU) (slots : Inputs s) : ∃ answer, SerialResult s (execute stagedCode s) answer := by
  let ready := execute stagedEntry s
  let wide := execute (roundSequence offsets) ready
  let reduced := execute reduceCode wide
  let stored := execute storeCode reduced
  let reported := execute [scalar (.addi 10 0 0) 2] stored
  let out := execute restoreCode reported
  obtain ⟨value, limbValue, _, high, pool, pointer, stack, link, mem, numerical⟩ := round_result s slots
  have body := reduction_effect wide high (by rw [mem, pool]; exact slots.pool)
  let answer := reduceOnce (accumLimbs wide)
  have reduction : accumLimbs reduced = answer := by
    change accumLimbs reduced = _
    exact body.1
  have storedEffect := store_effect reduced
  have storedPointer : reduced.reg 10 = s.reg 12 := body.2.2.2.trans pointer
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
  have reported_effect : reported.mem = stored.mem ∧ reported.reg 2 = stored.reg 2 ∧
      reported.reg 1 = stored.reg 1 ∧ reported.reg 10 = 0 := by
    have zero : stored.reg 0#5 = 0#64 := rfl
    simp (config := {decide := true}) [reported, execute, scalar, Op.step, zero,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step]
  have restored := restore_effect reported
  have run : execute stagedCode s = out := by
    rw [program_shape, execute_append, execute_append, execute_append, execute_append, execute_append]
  let left := (readLimbs (savedMemory s) (s.reg 10)).value
  let digits := readDigits ready offsets
  have digitsValue : encoded digits = (readLimbs (savedMemory s) (s.reg 11)).value := by
    have init : StandardCall.EntryFrame s ready := StandardCall.entry_effect s
    rw [show digits = _ from digit_words ready]
    change encoded ((limbs (readLimbs ready.mem (ready.reg 12))).map BitVec.toNat) = _
    rw [encoded_limbs, init.memory, init.right]
  have digitsBound : encoded digits < modulus := by rw [digitsValue]; exact slots.right
  have result : answer.value = referenceValue left (readLimbs (savedMemory s) (s.reg 11)).value := by
    change (reduceOnce _).value = _
    rw [reduceOnce_value, limbValue, numerical, ← digitsValue]
    exact reduce left digits rfl (readLimbs _ _).value_lt digitsBound
  rw [run]
  have reported_mem := reported_effect.1.trans saved
  have reported_stack := reported_effect.2.1.trans storedSP
  have reported_link := reported_effect.2.2.1.trans storedLink
  refine ⟨answer, ⟨restored.memory.trans reported_mem, result, ?_, ?_, ?_, restored.link.trans reported_link, ?_⟩⟩
  · exact (keeps_status restoreCode reported (by decide +kernel)).trans reported_effect.2.2.2
  · exact restored.pc.trans (congrArg (fun address => address &&& ~~~(1 : Addr)) reported_link)
  · rw [restored.stack, reported_stack]
    have release (p : Addr) : (p - 80#64) + 80#64 = p := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -(80#64) + 80#64 = 0#64 by decide +kernel, BitVec.add_zero]
    exact release (s.reg 2#5)
  · intro slot member
    rw [restored.restore slot member, reported_stack, restored.memory]

end Crypto.BlsFpMul.RISCV64.StandardCall
