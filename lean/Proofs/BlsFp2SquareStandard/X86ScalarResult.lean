import Proofs.BlsFp2SquareStandard.X86Invocation
import Proofs.BlsFpMul.X86Call
import Proofs.BlsFp2SquareStandard.Storage

namespace Crypto.BlsFp2SquareStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg (Words ofLE_words modulus)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion written_twice)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)


def backingMemory (sha : Bool) (op : Operation) (s : Cpu) : Arm64.Memory :=
  match op with
  | .multiply => if sha then byteView (Crypto.BlsFpMul.X86_64.ADX.afterSave s).mem
    else byteView (Crypto.BlsFpMul.X86_64.StandardCall.afterSave s).mem
  | .add | .subtract => byteView s.mem

structure ScalarResult (sha : Bool) (op : Operation) (s t : Cpu) where
  words : Words
  effect : FieldWrite (backingMemory sha op s) (byteView t.mem) (s.regs.get .rdx) words
  value : words.value = op.compute (memoryWords s (s.regs.get .rdi)).value
    (memoryWords s (s.regs.get .rsi)).value
  status : t.regs.get .rax = 0#64
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  live : t.ms = none

end Crypto.BlsFp2SquareStandard.X86_64
