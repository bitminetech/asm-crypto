import Proofs.KzgBatchInverse.Pass
import Proofs.KzgFrMul.X86Equal

namespace Crypto.Kzg.BatchInverse.X86_64.Multiply
open Crypto.Baseline (Address Region)
open Crypto.Kzg.FrInverse (encodeValue encode_mul)
open Crypto.Kzg.FrMul.X86_64
open Crypto.Kzg.FrMul (pack)
open EthLib.Cryptography.Bls (Fr)

set_option maxRecDepth 26000
set_option maxHeartbeats 700000
variable {base : Address}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_outside_delta)

theorem stack_effect (c : Invocation base) :
    Outside (scratchRegion c.cpu) (byteView c.cpu.mem) (byteView (Crypto.Kzg.FrMul.X86_64.pushed c.cpu).mem) :=
  fun p hp => pushed_byte c.cpu p (caller_outside_delta _ c.scratch.extent _ hp)

private theorem fromRun (c : Invocation base) (a b : Fr) (t : Cpu) (w : Crypto.P256.ModAdd.Words)
    (run : NativeResult c.cpu t w)
    (l : residue (byteView c.cpu.mem) (leftRegion c.cpu).base = encodeValue a)
    (r : residue (byteView c.cpu.mem) (rightRegion c.cpu).base = encodeValue b) :
    Stored (resultRegion c.cpu) (byteView (Crypto.Kzg.FrMul.X86_64.pushed c.cpu).mem)
      (byteView t.mem) (encodeValue (a*b)) := by
  have answer := run.value
  change w.value = Crypto.Kzg.FrMul.referenceValue
    (pack (wordsAt (Crypto.Kzg.FrMul.X86_64.pushed c.cpu).mem (leftRegion c.cpu).base))
    (pack (wordsAt (Crypto.Kzg.FrMul.X86_64.pushed c.cpu).mem (rightRegion c.cpu).base)) at answer
  rw [c.leftWord,c.rightWord,pack_words,pack_words] at answer
  change w.value = Crypto.Kzg.FrMul.referenceValue (residue (byteView c.cpu.mem) (leftRegion c.cpu).base)
    (residue (byteView c.cpu.mem) (rightRegion c.cpu).base) at answer
  rw [l,r,encode_mul] at answer
  rw [run.memory,← answer]
  have h := write_block (byteView (Crypto.Kzg.FrMul.X86_64.pushed c.cpu).mem) _ c.resultExtent rfl (outputWord w)
  exact h

theorem effect (c : Invocation base) (a b : Fr)
    (l : residue (byteView c.cpu.mem) (leftRegion c.cpu).base = encodeValue a)
    (r : residue (byteView c.cpu.mem) (rightRegion c.cpu).base = encodeValue b) :
    Stored (resultRegion c.cpu) (byteView (Crypto.Kzg.FrMul.X86_64.pushed c.cpu).mem)
      (byteView (execute program c.cpu).mem) (encodeValue (a*b)) :=
  fromRun c a b _ _ (native_result c.cpu base c.inputs c.stackExtent c.resultExtent
    c.stackResult c.returnCanonical) l r

end Crypto.Kzg.BatchInverse.X86_64.Multiply
