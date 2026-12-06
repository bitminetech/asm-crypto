import Proofs.Ed25519ScalarReduce.X86UpperRun
import Proofs.P256ModPow.X86Memory

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

open X86
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul (referenceBytes referenceValue)
open Crypto.P256.ModMul.X86_64 (NativeResult readLimbs)
open Crypto.P256.ModPow.X86_64 (written_limbs)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)

private theorem encoded_nat (n : Nat) (fits : n < 2 ^ 256) : ofLE (toLE 32 n) = n :=
  (ofLE_toLE 32 n).trans (Nat.mod_eq_of_lt fits)

private theorem encoded_words (w : Words) : ofLE (toLE 32 w.value) = w.value :=
  encoded_nat _ w.value_lt

theorem product_stored {base : Val} (call : ScalarMul.X86_64.Invocation base) {done : Cpu} {result : Words}
    (native : NativeResult (ScalarMul.X86_64.reordered call.cpu) done result) :
    readLimbs done.mem (ScalarMul.X86_64.resultRegion call.cpu).base = result :=
  written_limbs _ _ native.memory

theorem product_value {base : Val} (call : ScalarMul.X86_64.Invocation base) {done : Cpu} {result : Words}
    (native : NativeResult (ScalarMul.X86_64.reordered call.cpu) done result)
    (modulus : (readLimbs call.cpu.mem (ScalarMul.X86_64.tableRegion call.cpu).base).value = order) :
    let l := readLimbs call.cpu.mem (ScalarMul.X86_64.leftRegion call.cpu).base
    let r := readLimbs call.cpu.mem (ScalarMul.X86_64.rightRegion call.cpu).base
    result.value = referenceValue order l.value r.value := by
  let l := readLimbs call.cpu.mem (ScalarMul.X86_64.leftRegion call.cpu).base
  let r := readLimbs call.cpu.mem (ScalarMul.X86_64.rightRegion call.cpu).base
  obtain ⟨table, left, right⟩ := call.initial
  have bytes := native.value
  rw [table.trans modulus, left, right] at bytes
  change toLE 32 result.value = referenceBytes (toLE 32 order) (toLE 32 l.value) (toLE 32 r.value) at bytes
  rw [referenceBytes, encoded_words l, encoded_words r, encoded_nat order (by decide +kernel)] at bytes
  have value := congrArg ofLE bytes
  rwa [encoded_words result, encoded_nat _ ((montgomeryBound l.value r.value).trans (by decide +kernel))] at value

theorem product_bounded {base : Val} (call : ScalarMul.X86_64.Invocation base) {done : Cpu} {result : Words}
    (native : NativeResult (ScalarMul.X86_64.reordered call.cpu) done result)
    (modulus : (readLimbs call.cpu.mem (ScalarMul.X86_64.tableRegion call.cpu).base).value = order) :
    result.value < order := by
  rw [product_value call native modulus]
  exact montgomeryBound _ _

end Crypto.Ed25519.ScalarReduce.X86_64
