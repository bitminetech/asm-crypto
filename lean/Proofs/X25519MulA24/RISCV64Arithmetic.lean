import Proofs.X25519MulA24.RISCV64Program
import Proofs.X25519MulA24.Limbs
import Proofs.X25519Add.RISCV64Serial
import Proofs.Poly1305.RISCV64Emit

namespace Crypto.X25519.MulA24.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305 (mulWords addWord addWord_add)
open Crypto.Poly1305.RISCV64 (Op execute carry_bit_right)
open Crypto.X25519.Add (Word Words)
open Crypto.X25519.Add.RISCV64 (scalar frame execute_append resultWords memoryWords)

set_option maxRecDepth 8192 in
theorem first_column (s : CPU) :
    let out := execute (constant ++ lowProduct) s
    (out.reg 13#5, out.reg 28#5) = scaleWord (s.mem.read64 (s.reg 11#5)) 0#64 ∧
      out.reg 17#5 = multiplier ∧ frame s out [5, 13, 17, 28] := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  refine ⟨?_, ?_, ⟨?_, ?_⟩⟩
  · simp (config := {decide := true}) [constant, lowProduct, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, scaleWord_zero, zero,
      mulWords, Crypto.Poly1305.radix]
  · simp (config := {decide := true}) [constant, lowProduct, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, zero]
  · rfl
  · intro r untouched
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
    change r ≠ 5#5 ∧ r ≠ 13#5 ∧ r ≠ 17#5 ∧ r ≠ 28#5 at untouched
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · simp (config := {decide := true}) [constant, lowProduct, execute, scalar, Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, zero,
        untouched.1, untouched.2.1, untouched.2.2.1, untouched.2.2.2]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9500000 in
theorem column_effect (s : CPU) (d : Reg) (off : Addr)
    (dst : d ≠ 0#5 ∧ d ≠ 5#5 ∧ d ≠ 6#5 ∧ d ≠ 28#5 ∧ d ≠ 17#5)
    (factorSet : s.reg 17#5 = multiplier) :
    let out := execute (scaleColumn d off) s
    (out.reg d, out.reg 28#5) = scaleWord (s.mem.read64 (s.reg 11#5 + off)) (s.reg 28#5) := by
  obtain ⟨nz, t0, t1, t3, multiplierReg⟩ := dst
  let value := s.mem.read64 (s.reg 11#5 + off)
  let product := mulWords value multiplier
  let cin := s.reg 28#5
  have lower : BitVec.ofNat 64 (value.toNat * factor) = product.1 := rfl
  have upper : BitVec.ofNat 64 (value.toNat * factor / 2 ^ 64) = product.2 := rfl
  have flag := carry_bit_right product.1 cin
  simp (config := {decide := true}) [scaleColumn, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    nz, t0, t1, t3, Ne.symm t0, Ne.symm t1, Ne.symm t3, factorSet, scaleWord, addWord_add, Ne.symm multiplierReg, -BitVec.toNat_add]
  constructor
  · rfl
  · change (if (product.1 + cin).toNat < cin.toNat then 1#64 else 0#64) + product.2 =
      product.2 + BitVec.ofNat 64 (addWord product.1 cin false).2.toNat
    rw [flag, BitVec.add_comm (BitVec.ofNat 64 (addWord product.1 cin false).2.toNat)]

set_option maxRecDepth 8192 in
theorem column_frame (s : CPU) (d : Reg) (off : Addr) :
    frame s (execute (scaleColumn d off) s) [d, 5, 6, 28] := by
  refine ⟨rfl, ?_⟩
  intro r untouched
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at untouched
  change r ≠ d ∧ r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 28#5 at untouched
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · simp [scaleColumn, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      zero, untouched.1, untouched.2.1, untouched.2.2.1, untouched.2.2.2]

end Crypto.X25519.MulA24.RISCV64
