import Proofs.Ed25519FeMul.RISCV64Serial

namespace Crypto.Ed25519.FeMul.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Mul.RISCV64 (answer nthWord)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

/-- The local instruction run writes the exact 32-byte representative and returns success. -/
theorem output_exact (s : CPU) :
    let t := execute program s
    let a := memoryWords s (s.reg 10#5)
    let b := memoryWords s (s.reg 11#5)
    (memoryWords t (s.reg 12#5)).bytes = reference a.bytes b.bytes ∧
    EthLib.Base.ByteOrder.ofLE (memoryWords t (s.reg 12#5)).bytes % rfcPrime = rfcProduct a.bytes b.bytes ∧
    t.reg 10#5 = 0 := by
  obtain ⟨memory,sp,pc,status,exactAnswer⟩ := serial_result s
  have word (i : Fin 4) : (execute program s).mem.read64 (s.reg 12#5 + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer (execute argumentPermutation s)) i.val := by
    rw [memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have result : memoryWords (execute program s) (s.reg 12#5) = answer (execute argumentPermutation s) := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize answer (execute argumentPermutation s) = w at h0 h1 h2 h3 ⊢
    cases w
    simp [memoryWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, status⟩
  · rw [result]; exact exactAnswer
  · rw [result, exactAnswer]; exact reference_rfc _ _

end Crypto.Ed25519.FeMul.RISCV64
