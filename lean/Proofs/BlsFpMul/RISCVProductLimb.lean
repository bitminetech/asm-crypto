import Proofs.BlsFpMul.RISCVCode
import Proofs.KzgFrMul.RISCVProducts
import Proofs.KzgFrMul.MultiplyAccumulate
import Proofs.X25519Add.RISCV64Carry

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305 (Word addWord addWord_value addWord_add mulWords mulWords_value packWords)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right)
open Crypto.X25519.Add.RISCV64 (scalar flagValue)

open Crypto.Kzg.FrMul.RISCV64 (machineProduct machineProduct_matches)
open Crypto.Kzg.FrMul (multiplyAccumulate)

def productOutputs : List (Reg × Reg) := [(5, 13), (6, 14), (7, 15), (28, 16), (29, 17), (30, 8)]

private theorem carry_word (a b : Word) :
    (if (a + b).toNat < b.toNat then (1 : Word) else 0) = flagValue (addWord a b false).2 :=
  carry_bit_right a b

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem product_limb_effect (s : CPU) (dst left : Reg) (valid : (dst, left) ∈ productOutputs) :
    let out := execute (mac dst left) s
    let expected := machineProduct (s.reg left) (s.reg 31) (s.reg 22) (s.reg dst)
    out.reg dst = expected.1 ∧ out.reg 22 = expected.2 ∧ out.mem = s.mem := by
  have low (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat) = (mulWords a b).1 := rfl
  have high (a b : Word) : BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) = (mulWords a b).2 := rfl
  simp only [productOutputs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at valid
  rcases valid with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp (config := {decide := true}) only [mac, accumulateTail, scalar, execute, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, low, high, machineProduct, addWord_add,
      carry_word, Bool.false_eq_true, if_false, if_true, true_and, and_true]

set_option maxRecDepth 8192 in
theorem product_limb_keeps (s : CPU) (dst left r : Reg)
    (untouched : r ∉ [dst, 20, 21, 22]) :
    (execute (mac dst left) s).reg r = s.reg r := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  obtain ⟨dstReg, lo, hi, carry⟩ := untouched
  change r ≠ 20#5 at lo
  change r ≠ 21#5 at hi
  change r ≠ 22#5 at carry
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp (config := {decide := true}) [mac, accumulateTail, scalar, execute, List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      dstReg, lo, hi, carry, zero]

end Crypto.BlsFpMul.RISCV64
