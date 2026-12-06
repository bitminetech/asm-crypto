import Proofs.Ed25519ScalarReduce.ARMAddition

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 450000

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.P256.ModAdd (Words selectLimbs selectLimbs_value)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModMul (radix referenceValue referenceBytes)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem words_decode (w : Words) : ofLE (toLE 32 w.value) = w.value :=
  (EthLib.Base.ByteOrder.ofLE_toLE 32 w.value).trans (Nat.mod_eq_of_lt w.value_lt)

theorem order_lt_radix : order < radix := by decide +kernel

private theorem decode_nat (n : Nat) (fits : n < radix) : ofLE (toLE 32 n) = n :=
  (EthLib.Base.ByteOrder.ofLE_toLE 32 n).trans (Nat.mod_eq_of_lt fits)

theorem montgomery_decode {left : Words} {right : Nat} (fits : right < radix) :
    ofLE (referenceBytes (toLE 32 order) (toLE 32 left.value) (toLE 32 right)) =
      referenceValue order left.value right := by
  rw [referenceBytes, decode_nat order order_lt_radix, words_decode left, decode_nat right fits]
  exact decode_nat (referenceValue order left.value right)
    ((montgomeryBound left.value right).trans order_lt_radix)

theorem mod_add_encoded (a b m : Words) (ab : a.value < m.value) (bb : b.value < m.value) :
    toLE 32 (selectLimbs a b m).value =
      Crypto.P256.ModAdd.referenceBytes (toLE 32 a.value) (toLE 32 b.value) (toLE 32 m.value) := by
  rw [Crypto.P256.ModAdd.referenceBytes, words_decode, words_decode, words_decode, selectLimbs_value _ _ _ ab bb]

attribute [local irreducible] afterAddition afterUpperMultiply readLimbs writeLimbs

theorem Invocation.addition_sum {base : Addr} (call : Invocation base) :
    ∃ sum : Words,
      readLimbs (afterAddition call.cpu).mem (localsRegion call.cpu).base = sum ∧
      sum.value < order ∧
      let m := toLE 32 order
      let low := referenceBytes m (toLE 32 (lowHalf call.cpu).value) (toLE 32 (radix ^ 2 % order))
      let high := referenceBytes m (toLE 32 (highHalf call.cpu).value) (toLE 32 (radix ^ 3 % order))
      toLE 32 sum.value = Crypto.P256.ModAdd.referenceBytes low high m := by
  obtain ⟨low, lower⟩ := call.lower_result
  obtain ⟨high, upper⟩ := call.upper_result
  let mem := (afterUpperMultiply call.cpu).mem
  have pool : SamePool base call.cpu.mem mem := fun p here =>
    call.after_upper_shared p (fun hit => call.stackPool _ ⟨hit, here⟩)
  let modulus := readLimbs mem (poolRegion base).base
  have modulusValue : modulus.value = order := call.actual_modulus pool
  have positive : 0 < order := by decide +kernel
  have lv := congrArg ofLE lower.encoded
  have lowFits : radix ^ 2 % order < radix := (Nat.mod_lt _ positive).trans order_lt_radix
  rw [words_decode, montgomery_decode (left := lowHalf call.cpu) lowFits] at lv
  have hv := congrArg ofLE upper.encoded
  have highFits : radix ^ 3 % order < radix := (Nat.mod_lt _ positive).trans order_lt_radix
  rw [words_decode, montgomery_decode (left := highHalf call.cpu) highFits] at hv
  have lowBound : low.value < modulus.value := by rw [modulusValue, lv]; exact montgomeryBound _ _
  have highBound : high.value < modulus.value := by rw [modulusValue, hv]; exact montgomeryBound _ _
  have encoded := mod_add_encoded low high modulus lowBound highBound
  rw [lower.encoded, upper.encoded, modulusValue] at encoded
  obtain ⟨_, _, memory, _, _, _⟩ := call.addition_native_call
  have stored : readLimbs (afterAddition call.cpu).mem (localsRegion call.cpu).base =
      selectLimbs low high modulus := by
    rw [memory, read_written, call.lower_words_preserved lower upper, call.upper_words_written upper]
  refine ⟨_, stored, ?_, encoded⟩
  rw [selectLimbs_value _ _ _ lowBound highBound, modulusValue]
  exact Nat.mod_lt _ positive

end Crypto.Ed25519.ScalarReduce.ARM64
