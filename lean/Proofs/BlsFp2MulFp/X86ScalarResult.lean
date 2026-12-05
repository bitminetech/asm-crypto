import Proofs.BlsFpNeg.X86Arithmetic
import Proofs.BlsFp2MulFp.X86Invocation
import Proofs.BlsFpMul.X86Call
import Proofs.BlsFp2MulFp.Storage

namespace Crypto.BlsFp2MulFp.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg (Words ofLE_words modulus)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion written_twice)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpMul.X86_64 (pushed wordsAt pack_words)

def backingMemory (s : Cpu) := byteView (pushed s).mem

structure ScalarResult (s t : Cpu) where
  words : Words
  effect : FieldWrite (backingMemory s) (byteView t.mem) (s.regs.get .rdi) words
  value : words.value = Crypto.BlsFpMul.referenceValue (memoryWords s (s.regs.get .rsi)).value
    (memoryWords s (s.regs.get .rdx)).value
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : t.ms = none

set_option maxRecDepth 15000 in
theorem multiplication_value {curr out : Cpu} {answer : Words}
    (effect : Crypto.BlsFpMul.X86_64.NativeResult curr out answer)
    (left : wordsAt (pushed curr).mem (curr.regs.get .rsi) = wordsAt curr.mem (curr.regs.get .rsi))
    (right : wordsAt (pushed curr).mem (curr.regs.get .rdx) = wordsAt curr.mem (curr.regs.get .rdx))
    (valid : (fieldRegion (curr.regs.get .rdi)).Valid) :
    Nonempty (ScalarResult curr out) := by
  have numeric := effect.value
  rw [left, right, pack_words, pack_words] at numeric
  have write : FieldWrite (byteView (pushed curr).mem) (byteView out.mem) (curr.regs.get .rdi) answer := by
    rw [effect.memory]
    exact FieldWrite.of_store _ _ _ valid
  exact ⟨⟨answer, write, numeric, effect.stack, effect.returns, effect.live⟩⟩

end Crypto.BlsFp2MulFp.X86_64
