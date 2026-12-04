import Proofs.P256ModMul.RISCVReturn

namespace Crypto.P256.ModMul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.Kzg.FrMul (pack pack_eq_encoded encoded)
open EthLib.Base.ByteOrder (toLE ofLE)

def initialModulus (s : CPU) : Nat := (readLimbs (savedMemory s) (s.reg 13)).value

def initialInverse (s : CPU) : Nat := ((savedMemory s).read64 (s.reg 13 + 32#64)).toNat

def initialLeft (s : CPU) : Nat := (readLimbs (savedMemory s) (s.reg 11)).value

def initialRight (s : CPU) : Nat := (readLimbs (savedMemory s) (s.reg 12)).value

structure Inputs (s : CPU) : Prop where
  modulus : Modulus (initialModulus s) (initialInverse s)
  left : initialLeft s < initialModulus s
  right : initialRight s < initialModulus s

private theorem execute_append (a b : List Op) (s : CPU) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

set_option maxRecDepth 32768 in
theorem partitions : program = entry ++ roundSequence offsets ++ (subtract ++ select) ++ writeResult ++ restore := by
  decide +kernel

private theorem pack_words (m : Memory) (p : Addr) : pack (loadWords m p) = (readLimbs m p).value := by
  simp only [loadWords, readLimbs, Words.value, pack, Nat.mul_zero, Nat.add_zero]
  ring

private theorem digit_words (s : CPU) :
    encoded (readDigits s offsets) = (readLimbs s.mem (s.reg 12)).value := by
  have same : readDigits s offsets = (loadWords s.mem (s.reg 12)).map BitVec.toNat := by
    simp [readDigits, offsets, digit, loadWords]
  rw [same, ← pack_eq_encoded, pack_words]

structure Reduced (s out : CPU) : Prop where
  memory : out.mem = savedMemory s
  stack : out.reg 2 = savedStack s
  destination : out.reg 10 = s.reg 10
  link : out.reg 1 = s.reg 1
  value : (accumLimbs out).value = referenceValue (initialModulus s) (initialLeft s) (initialRight s)

attribute [local irreducible] execute

theorem numeric_result (s : CPU) (args : Inputs s) :
    Reduced s (execute (subtract ++ select) (execute (roundSequence offsets) (execute entry s))) := by
  let ready := execute entry s
  let wide := execute (roundSequence offsets) ready
  let reduced := execute (subtract ++ select) wide
  have start : EntryResult s ready := entry_effect s
  obtain ⟨computed, frame⟩ := rounds_numeric ready offsets
  obtain ⟨chosen, sp, dest, link, mem⟩ := reduction_effect wide
  have table : pack (constantsWords ready) = initialModulus s := by
    rw [← modulus_packed, start.memory, start.table]
    rfl
  have inverse : (constantWord ready 32).toNat = initialInverse s := by
    simp only [constantWord, initialInverse, start.memory, start.table]
    rfl
  have left : pack (inputWords ready) = initialLeft s := by rw [start.left, pack_words]; rfl
  have right : encoded (readDigits ready offsets) = initialRight s := by
    rw [digit_words, start.memory, start.right]
    rfl
  have originalModulus : (readLimbs wide.mem (wide.reg 13)).value = initialModulus s := by
    rw [frame.memory, frame.registers 13 (by decide), start.memory, start.table]
    rfl
  have space : initialLeft s < radix := (readLimbs (savedMemory s) (s.reg 11)).value_lt
  let digits := readDigits ready offsets
  have count : digits.length = 4 := rfl
  have rightFits : encoded digits < initialModulus s := by rw [right]; exact args.right
  have calculation : wideValue (accumLimbs wide) (wide.reg 29) =
      digits.foldl (step (initialModulus s) (initialInverse s) (initialLeft s)) 0 := by
    rw [accumulator_wide, computed, start.clear, transition, table, inverse, left]
  have fit : wideValue (accumLimbs wide) (wide.reg 29) < 2 * (readLimbs wide.mem (wide.reg 13)).value := by
    rw [calculation, originalModulus]
    exact accumulation_reduced_bound _ _ _ args.modulus digits count space rightFits
  refine ⟨mem.trans (frame.memory.trans start.memory), sp.trans ((frame.registers 2 (by decide)).trans start.stack),
    dest.trans ((frame.registers 10 (by decide)).trans start.output),
    link.trans ((frame.registers 1 (by decide)).trans start.link), ?_⟩
  change (accumLimbs reduced).value = _
  change accumLimbs reduced = _ at chosen
  rw [chosen, reduceWide_value _ _ _ fit, calculation, originalModulus]
  simpa only [right, digits] using reduce (initialModulus s) (initialInverse s) (initialLeft s)
    args.modulus digits count space rightFits

structure SerialResult (s out : CPU) (words : Words) : Prop where
  memory : out.mem = writeLimbs (savedMemory s) (s.reg 10) words
  pc : out.pc = s.reg 1 &&& ~~~(1 : Addr)
  stack : out.reg 2 = s.reg 2
  link : out.reg 1 = s.reg 1
  restored : ∀ slot ∈ saveRegs.zipIdx,
    out.reg slot.1 = out.mem.read64 (savedStack s + BitVec.ofNat 64 (8 * slot.2))
  functional : toLE 32 words.value = referenceBytes (toLE 32 (initialModulus s)) (toLE 32 (initialLeft s))
    (toLE 32 (initialRight s))

theorem computed_output (s : CPU) (args : Inputs s) :
    ∃ words, SerialResult s (execute program s) words := by
  let mid := execute (subtract ++ select) (execute (roundSequence offsets) (execute entry s))
  let stored := execute writeResult mid
  have reduced : Reduced s mid := numeric_result s args
  have saved : StoredResult mid stored := store_effect mid
  have back := restore_effect stored
  have storeReg (r : Reg) : stored.reg r = mid.reg r := by simp only [CPU.reg, saved.registers]
  have rebased (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [EthLib.Base.ByteOrder.ofLE_toLE]
    exact Nat.mod_eq_of_lt w.value_lt
  have computes : execute program s = execute restore stored := by
    simp only [partitions, execute_append, stored, mid]
  rw [computes]
  refine ⟨accumLimbs mid, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [back.memory, saved.memory, reduced.memory, reduced.destination]
  · rw [back.pc, storeReg, reduced.link]
  · rw [back.stack, storeReg, reduced.stack, savedStack, BitVec.sub_add_cancel]
  · exact back.link.trans ((storeReg 1).trans reduced.link)
  · intro slot member
    rw [back.restore slot member, back.memory, storeReg, reduced.stack]
  · rw [reduced.value, referenceBytes, initialModulus, initialLeft, initialRight, rebased, rebased, rebased]

end Crypto.P256.ModMul.RISCV64
