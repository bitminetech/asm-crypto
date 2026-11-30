import Mathlib.Tactic.IntervalCases
import Std.Tactic.BVDecide

namespace Crypto.ChaCha20

/-- Close fixed-width identities by normalization or by checking each bit in Lean. -/
macro "bv_kernel" : tactic =>
  `(tactic| first
    | (bv_normalize; done)
    | (apply BitVec.eq_of_getLsbD_eq
       intro i hi
       try simp only [BitVec.truncate_eq_setWidth, UInt32.toBitVec_ofNat, UInt32.toBitVec_sub,
         BitVec.reduceSub, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq', BitVec.toNat_ofNat, Nat.reduceMod]
       interval_cases i <;>
         simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
           BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append,
           BitVec.toNat_ofNat, Nat.reduceMod, Nat.zero_add, Nat.add_zero,
           BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_zero,
           Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, decide_true, decide_false, if_true, if_false,
           Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, Bool.and_true, Bool.and_false,
           Bool.xor_false, Bool.false_xor, Bool.not_false, Bool.not_true] <;>
         (try simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append,
           BitVec.getLsbD_of_ge, Nat.reduceLT, Nat.reduceSub, decide_true, decide_false, if_true, if_false]) <;>
         (try simp (config := {decide := true}) [BitVec.getLsbD_of_ge]) <;>
         (try simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append,
           Nat.reduceLT, Nat.reduceSub, if_true, if_false]) <;> rfl))

end Crypto.ChaCha20
