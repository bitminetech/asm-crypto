import Proofs.P256ModMul.X86ABI

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.Poly1305 (Word)
open Crypto.P256.ModAdd (Words)
open Crypto.Kzg.FrMul (pack pack_eq_encoded encoded)
open Crypto.Kzg.FrMul.X86_64 (inputWord limbWords)
open EthLib.Base.ByteOrder (toLE ofLE)

def readLimbs (m : Mem) (p : Word) : Words :=
  ⟨m.readSize .q p, m.readSize .q (p + 8#64), m.readSize .q (p + 16#64), m.readSize .q (p + 24#64)⟩

def initialModulus (s : Cpu) : Nat := (readLimbs (pushedMemory s 6) (s.regs.get .rcx)).value

def initialInverse (s : Cpu) : Nat := ((pushedMemory s 6).readSize .q (s.regs.get .rcx + 32#64)).toNat

def initialLeft (s : Cpu) : Nat := (readLimbs (pushedMemory s 6) (s.regs.get .rsi)).value

def initialRight (s : Cpu) : Nat := (readLimbs (pushedMemory s 6) (s.regs.get .rdx)).value

structure InputValues (s : Cpu) : Prop where
  live : s.ms = none
  modulus : Modulus (initialModulus s) (initialInverse s)
  left : initialLeft s < initialModulus s
  right : initialRight s < initialModulus s

private theorem execute_append (a b : List Instr) (s : Cpu) :
    execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

set_option maxRecDepth 32768 in
theorem partitions : code = entry ++ roundSequence slots ++ (subtract ++ select) ++ stores ++ restore := by
  decide +kernel

private theorem pack_words (m : Mem) (p : Word) :
    pack [m.readSize .q p, m.readSize .q (p + 8#64), m.readSize .q (p + 16#64), m.readSize .q (p + 24#64)] =
      (readLimbs m p).value := by
  simp only [readLimbs, Words.value, pack, Nat.mul_zero, Nat.add_zero]
  ring

private theorem table_value (s : Cpu) : (modulusLimbs s).value = (readLimbs s.mem (s.regs.get .rcx)).value := by
  simp [modulusLimbs, inputWord, readLimbs]

private theorem digit_words (s : Cpu) :
    encoded (readDigits s slots) = (readLimbs s.mem (s.regs.get .rbx)).value := by
  let words := [s.mem.readSize .q (s.regs.get .rbx), s.mem.readSize .q (s.regs.get .rbx + 8#64),
    s.mem.readSize .q (s.regs.get .rbx + 16#64), s.mem.readSize .q (s.regs.get .rbx + 24#64)]
  have same : readDigits s slots = words.map BitVec.toNat := by
    simp [readDigits, slots, words, inputWord]
  rw [same, ← pack_eq_encoded]
  exact pack_words _ _

structure Reduced (s out : Cpu) : Prop where
  memory : out.mem = pushedMemory s 6
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp - 48#64
  destination : out.regs.get .rdi = s.regs.get .rdi
  value : (accumLimbs out).value = referenceValue (initialModulus s) (initialLeft s) (initialRight s)

attribute [local irreducible] execute

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem numeric_result (s : Cpu) (args : InputValues s) :
    Reduced s (execute (subtract ++ select) (execute (roundSequence slots) (execute entry s))) := by
  let ready := execute entry s
  let wide := execute (roundSequence slots) ready
  let reduced := execute (subtract ++ select) wide
  have start : EntryResult s ready := entry_effect s args.live
  obtain ⟨computed, frame⟩ := rounds_numeric ready start.live slots
  obtain ⟨chosen, mem, live, sp, dest, _⟩ := reduction_effect wide frame.live
  have table : pack (modulusWords ready) = initialModulus s := by
    rw [← modulus_packed, table_value, start.memory, start.table]
    rfl
  have inverse : (inverseWord ready).toNat = initialInverse s := by
    simp only [inverseWord, inputWord, initialInverse, start.memory, start.table]
    rfl
  have left : pack (leftWords ready) = initialLeft s := by
    let m := pushedMemory s 6
    let p := s.regs.get .rsi
    unfold leftWords inputWord initialLeft
    rw [start.memory, start.input]
    change pack [m.readSize .q (p + 0#64), m.readSize .q (p + 8#64), m.readSize .q (p + 16#64),
      m.readSize .q (p + 24#64)] = (readLimbs m p).value
    rw [BitVec.add_zero]
    exact pack_words _ _
  have right : encoded (readDigits ready slots) = initialRight s := by
    rw [digit_words, start.memory, start.pair]
    rfl
  have originalModulus : (modulusLimbs wide).value = initialModulus s := by
    rw [modulus_packed, frame.table, table]
  have space : initialLeft s < radix := (readLimbs (pushedMemory s 6) (s.regs.get .rsi)).value_lt
  let digits := readDigits ready slots
  have count : digits.length = 4 := rfl
  have rightFits : encoded digits < initialModulus s := by rw [right]; exact args.right
  have calculation : wideValue (accumLimbs wide) (wide.regs.get .r12) =
      digits.foldl (step (initialModulus s) (initialInverse s) (initialLeft s)) 0 := by
    rw [accumulator_wide, computed, start.zero, transition, table, inverse, left]
  have fit : wideValue (accumLimbs wide) (wide.regs.get .r12) < 2 * (modulusLimbs wide).value := by
    rw [calculation, originalModulus]
    exact accumulation_reduced_bound _ _ _ args.modulus digits count space rightFits
  refine ⟨mem.trans (frame.mem.trans start.memory), live, sp.trans ((frame.kept .rsp (by simp [roundKeeps])).trans start.stack),
    dest.trans ((frame.kept .rdi (by simp [roundKeeps])).trans start.output), ?_⟩
  change (accumLimbs reduced).value = _
  change accumLimbs reduced = _ at chosen
  rw [chosen, reduceWide_value _ _ _ fit, calculation, originalModulus]
  simpa only [right, digits] using reduce (initialModulus s) (initialInverse s) (initialLeft s)
    args.modulus digits count space rightFits

def reducedState (s : Cpu) : Cpu := execute (subtract ++ select) (execute (roundSequence slots) (execute entry s))

def writtenState (s : Cpu) : Cpu := execute stores (reducedState s)

theorem computed_output (s : Cpu) (args : InputValues s) :
    let out := writtenState s
    ∃ words : Words, out.mem = writeLimbs (pushedMemory s 6) (s.regs.get .rdi) words ∧
      out.regs.get .rsp = s.regs.get .rsp - 48#64 ∧ out.ms = none ∧
      toLE 32 words.value = referenceBytes (toLE 32 (initialModulus s)) (toLE 32 (initialLeft s))
        (toLE 32 (initialRight s)) := by
  let ready := reducedState s
  have h : Reduced s ready := numeric_result s args
  obtain ⟨written, regs, _, active⟩ := write_effect ready h.live
  have rebased (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [EthLib.Base.ByteOrder.ofLE_toLE]
    exact Nat.mod_eq_of_lt w.value_lt
  refine ⟨accumLimbs ready, ?_, ?_, active, ?_⟩
  · change (execute stores ready).mem = _
    rw [written, h.memory, h.destination]
  · change (execute stores ready).regs.get .rsp = _
    rw [regs, h.stack]
  · rw [h.value, referenceBytes, initialModulus, initialLeft, initialRight, rebased, rebased, rebased]

end Crypto.P256.ModMul.X86_64
