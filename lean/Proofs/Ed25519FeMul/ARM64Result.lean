import Proofs.Ed25519FeMul.ARM64Composition

namespace Crypto.Ed25519.FeMul.ARM64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.X25519.Add (Word Words)
open Crypto.X25519.Add.ARM64 (readWords storeWords)
open Crypto.X25519.Mul.ARM64 (resultWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

def nthWord (w : Words) (i : Nat) : Word :=
  match i with
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

private theorem stores_as_words (m : Arm64.Memory) (p : BitVec 64) (w : Words) :
    storeWords m p w = writeWords m p (nthWord w) 4 := by
  simp [storeWords, writeWords, nthWord]

/-- The local instruction run writes the exact 32-byte representative and returns success. -/
theorem output_exact (s : Arm64.State)
    (ops : Crypto.X25519.Add.ARM64.Operands (runDecoded argumentPermutation s))
    (aligned : (runDecoded argumentPermutation s).spAligned = true)
    (stack : Crypto.X25519.Mul.ARM64.StackRead (runDecoded argumentPermutation s).mem
        (Crypto.X25519.Mul.ARM64.scratch (runDecoded argumentPermutation s)) ∧
      Crypto.X25519.Mul.ARM64.StackWrite (runDecoded argumentPermutation s).mem
        (Crypto.X25519.Mul.ARM64.scratch (runDecoded argumentPermutation s))) :
    let t := runDecoded program s
    let a := readWords s.mem (s.readReg64 .x0)
    let b := readWords s.mem (s.readReg64 .x1)
    (readWords t.mem (s.readReg64 .x2)).bytes = reference a.bytes b.bytes ∧
    EthLib.Base.ByteOrder.ofLE (readWords t.mem (s.readReg64 .x2)).bytes % rfcPrime = rfcProduct a.bytes b.bytes ∧
    t.readReg64 .x0 = 0 := by
  obtain ⟨memory,sp,pc,st,status,exactAnswer⟩ := serial_result s ops aligned stack
  have word (i : Fin 4) : (runDecoded program s).mem.read64 (s.readReg64 .x2 + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (resultWords (runDecoded argumentPermutation s)) i.val := by
    rw [memory, stores_as_words]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have result : readWords (runDecoded program s).mem (s.readReg64 .x2) =
      resultWords (runDecoded argumentPermutation s) := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize resultWords (runDecoded argumentPermutation s) = w at h0 h1 h2 h3 ⊢
    cases w
    simp [readWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨?_, ?_, status⟩
  · rw [result]; exact exactAnswer
  · rw [result, exactAnswer]; exact reference_rfc _ _

end Crypto.Ed25519.FeMul.ARM64
