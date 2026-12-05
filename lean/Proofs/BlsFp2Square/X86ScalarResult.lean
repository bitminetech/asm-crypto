import Proofs.BlsFp2Square.X86Invocation
import Proofs.BlsFpMul.X86Call
import Proofs.BlsFp2Square.Storage

namespace Crypto.BlsFp2Square.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg (Words ofLE_words modulus)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion written_twice)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpMul.X86_64 (pushed wordsAt pack_words)

def backingMemory (op : Operation) (s : Cpu) : Arm64.Memory :=
  match op with
  | .multiply => byteView (pushed s).mem
  | .add | .subtract => byteView s.mem

structure ScalarResult (op : Operation) (s t : Cpu) where
  words : Words
  effect : FieldWrite (backingMemory op s) (byteView t.mem) (s.regs.get .rdi) words
  value : words.value = op.compute (memoryWords s (s.regs.get .rsi)).value
    (memoryWords s (s.regs.get .rdx)).value
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : t.ms = none

set_option maxRecDepth 15000 in
theorem addition_value (curr : Cpu) (live : curr.ms = none)
    (boundary : Crypto.BlsFpAdd.X86_64.Boundary curr)
    (valid : (fieldRegion (curr.regs.get .rdi)).Valid) :
    Nonempty (ScalarResult .add curr (execute Crypto.BlsFpAdd.X86_64.code curr)) := by
  let a := memoryWords curr (curr.regs.get .rsi)
  let b := memoryWords curr (curr.regs.get .rdx)
  have numeric := Crypto.BlsFpAdd.residues_reference a b boundary.left boundary.right
  rw [Crypto.BlsFpAdd.reference, ofLE_words, ofLE_words] at numeric
  obtain ⟨memory, status, returnPC, stack⟩ := Crypto.BlsFpAdd.X86_64.serial curr live boundary
  have effect : FieldWrite (byteView curr.mem) (byteView (execute Crypto.BlsFpAdd.X86_64.code curr).mem)
      (curr.regs.get .rdi) (Crypto.BlsFpAdd.addResidues a b) := by
    rw [memory]
    exact written_twice _ _ _ _ valid
  exact ⟨⟨Crypto.BlsFpAdd.addResidues a b, effect, numeric, stack, returnPC, status⟩⟩

theorem subtraction_value {curr out : Cpu} {answer : Words}
    (memory : byteView out.mem = writeWords (byteView curr.mem) (curr.regs.get .rdi) answer)
    (chosen : answer = Crypto.BlsFpSub.subtractResidues (readWords (byteView curr.mem) (curr.regs.get .rsi))
      (readWords (byteView curr.mem) (curr.regs.get .rdx)))
    (left : (memoryWords curr (curr.regs.get .rsi)).value < modulus)
    (right : (memoryWords curr (curr.regs.get .rdx)).value < modulus)
    (stack : out.regs.get .rsp = curr.regs.get .rsp + 8#64)
    (returns : out.rip = curr.mem.readSize .q (curr.regs.get .rsp)) (live : out.ms = none)
    (valid : (fieldRegion (curr.regs.get .rdi)).Valid) :
    Nonempty (ScalarResult .subtract curr out) := by
  have numeric := Crypto.BlsFpSub.residues_reference _ _ left right
  rw [Crypto.BlsFpSub.reference, ofLE_words, ofLE_words] at numeric
  have effect : FieldWrite (byteView curr.mem) (byteView out.mem) (curr.regs.get .rdi) answer := by
    rw [memory]
    exact FieldWrite.of_store _ _ _ valid
  refine ⟨⟨answer, effect, ?_, stack, returns, live⟩⟩
  rw [chosen, ← words_view, ← words_view]
  exact numeric

theorem multiplication_value {curr out : Cpu} {answer : Words}
    (effect : MontgomeryResult curr out answer)
    (left : wordsAt (pushed curr).mem (curr.regs.get .rsi) = wordsAt curr.mem (curr.regs.get .rsi))
    (right : wordsAt (pushed curr).mem (curr.regs.get .rdx) = wordsAt curr.mem (curr.regs.get .rdx))
    (valid : (fieldRegion (curr.regs.get .rdi)).Valid) :
    Nonempty (ScalarResult .multiply curr out) := by
  have numeric := effect.value
  rw [left, right, pack_words, pack_words] at numeric
  have write : FieldWrite (byteView (pushed curr).mem) (byteView out.mem) (curr.regs.get .rdi) answer := by
    rw [effect.memory]
    exact FieldWrite.of_store _ _ _ valid
  exact ⟨⟨answer, write, numeric, effect.stack, effect.returns, effect.live⟩⟩

end Crypto.BlsFp2Square.X86_64
