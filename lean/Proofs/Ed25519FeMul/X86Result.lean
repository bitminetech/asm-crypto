import Proofs.Ed25519FeMul.X86Composition

namespace Crypto.Ed25519.FeMul.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Mul.X86_64 (answer nthWord writes_byteView)
open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

/-- The local instruction run writes the exact 32-byte representative and returns success. -/
theorem output_exact (s : Cpu) (live : s.ms = none)
    (left : Crypto.X25519.Mul.X86_64.SpanOutside ((execute argumentPermutation s).regs.get .rsi)
      (Crypto.X25519.Mul.X86_64.stackBase (execute argumentPermutation s)))
    (right : Crypto.X25519.Mul.X86_64.SpanOutside ((execute argumentPermutation s).regs.get .rdx)
      (Crypto.X25519.Mul.X86_64.stackBase (execute argumentPermutation s)))
    (canonical : canonical ((execute argumentPermutation s).mem.readSize .q
      ((execute argumentPermutation s).regs.get .rsp)) = true)
    (linkOutside : ∀ i : Fin 8, 32 ≤ (((execute argumentPermutation s).regs.get .rsp +
      BitVec.ofNat 64 i.val - (execute argumentPermutation s).regs.get .rdi)).toNat) :
    let out := execute program s
    let a := memoryWords s (s.regs.get .rdi)
    let b := memoryWords s (s.regs.get .rsi)
    (memoryWords out (s.regs.get .rdx)).bytes = reference a.bytes b.bytes ∧
    EthLib.Base.ByteOrder.ofLE (memoryWords out (s.regs.get .rdx)).bytes % rfcPrime = rfcProduct a.bytes b.bytes ∧
    out.regs.get .rax = 0 := by
  obtain ⟨memory,sp,status,pc,active⟩ := serial_effect s live left right canonical linkOutside
  obtain ⟨_,_,_,out,_,_⟩ := permutation_facts s live
  have word (i : Fin 4) : (execute program s).mem.readSize .q
      ((execute argumentPermutation s).regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer (execute argumentPermutation s)) i.val := by
    rw [byteView_read64, memory, writes_byteView]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have result : memoryWords (execute program s) ((execute argumentPermutation s).regs.get .rdi) =
      answer (execute argumentPermutation s) := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize answer (execute argumentPermutation s) = w at h0 h1 h2 h3 ⊢
    cases w
    simp [memoryWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0,h1,h2,h3⟩
  rw [out] at result
  have exactAnswer := answer_exact s live
  refine ⟨?_, ?_, status⟩
  · rw [result]; exact exactAnswer
  · rw [result, exactAnswer]; exact reference_rfc _ _

end Crypto.Ed25519.FeMul.X86_64
