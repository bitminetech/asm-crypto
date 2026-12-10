import Proofs.Ed25519FeMul.RISCV64Composition

namespace Crypto.Ed25519.FeMul.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)

attribute [local irreducible] program execute Crypto.X25519.Mul.RISCV64.program

set_option maxRecDepth 16384 in
/-- Serial local-model result; Sail fetch and retirement remain separate obligations. -/
theorem serial_result (s : CPU) :
    let t := execute argumentPermutation s
    let out := execute program s
    out.mem = Crypto.HMACSHA256.ARM64.writeWords (Crypto.X25519.Mul.RISCV64.stackImage t)
      (s.reg 12#5) (Crypto.X25519.Mul.RISCV64.nthWord (Crypto.X25519.Mul.RISCV64.answer t)) 4 ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.pc = (s.reg 1#5 &&& ~~~1#64) ∧ out.reg 10#5 = 0 ∧
    (Crypto.X25519.Mul.RISCV64.answer t).bytes =
      reference (Crypto.X25519.Add.RISCV64.memoryWords s (s.reg 10#5)).bytes
        (Crypto.X25519.Add.RISCV64.memoryWords s (s.reg 11#5)).bytes := by
  obtain ⟨pMem,pSP,pLR,pOut,pLeft,pRight⟩ := permutation_facts s
  obtain ⟨memory,sp,pc⟩ := Crypto.X25519.Mul.RISCV64.serial_effect (execute argumentPermutation s)
  rw [composed_execution s]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Crypto.RISCV64.memory_put, ← pOut]; exact memory
  · simpa only [Crypto.RISCV64.reg_put, ↓reduceIte, pSP] using sp
  · simpa only [Crypto.RISCV64.pc_put, pLR] using pc
  · simp only [Crypto.RISCV64.reg_put]; split <;> rfl
  · unfold Crypto.X25519.Mul.RISCV64.answer Crypto.X25519.Mul.RISCV64.inputA
      Crypto.X25519.Mul.RISCV64.inputB
    have left : Crypto.X25519.Add.RISCV64.memoryWords (execute argumentPermutation s)
        ((execute argumentPermutation s).reg 11#5) =
        Crypto.X25519.Add.RISCV64.memoryWords s (s.reg 10#5) := by
      simp only [Crypto.X25519.Add.RISCV64.memoryWords, pMem, pLeft]
    have right : Crypto.X25519.Add.RISCV64.memoryWords (execute argumentPermutation s)
        ((execute argumentPermutation s).reg 12#5) =
        Crypto.X25519.Add.RISCV64.memoryWords s (s.reg 11#5) := by
      simp only [Crypto.X25519.Add.RISCV64.memoryWords, pMem, pRight]
    change Crypto.X25519.Add.RISCV64.memoryWords (execute argumentPermutation s)
      ((execute argumentPermutation s).reg 11) = _ at left
    change Crypto.X25519.Add.RISCV64.memoryWords (execute argumentPermutation s)
      ((execute argumentPermutation s).reg 12) = _ at right
    rw [left, right]
    exact scaled_reduction_exact (Crypto.X25519.Add.RISCV64.memoryWords s (s.reg 10#5))
      (Crypto.X25519.Add.RISCV64.memoryWords s (s.reg 11#5))

end Crypto.Ed25519.FeMul.RISCV64
