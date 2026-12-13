import Proofs.Ed25519Verify.X86PointData

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.X25519.Add (Words ofLE_words)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.Ed25519.Sub.X86_64 (answer inputA inputB storeWords leftAddr rightAddr resultAddr)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open EthLib.Base.ByteOrder (ofLE toLE_ofLE)
open Crypto.Curve25519Sub (final_arithmetic)

private def limb (w : Words) (i : Nat) : Val :=
  match i with
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

private theorem store_eq (m : Arm64.Memory) (p : Val) (w : Words) :
    storeWords m p w = writeWords m p (limb w) 4 := by
  simp [storeWords, writeWords, limb, BitVec.add_zero]

theorem written_field {m : Mem} {t : Cpu} {p : Val} {w : Words}
    (memory : byteView t.mem = storeWords (byteView m) p w) :
    fieldAt t p = w.bytes := by
  have get (i : Nat) (fit : i < 4) :
      t.mem.readSize .q (p + BitVec.ofNat 64 (8 * i)) = limb w i := by
    rw [byteView_read64, memory, store_eq]
    exact writeWords_word _ _ _ 4 i fit (by decide)
  have g₀ := get 0 (by decide)
  have g₁ := get 1 (by decide)
  have g₂ := get 2 (by decide)
  have g₃ := get 3 (by decide)
  change t.mem.readSize .q (p + 0#64) = w.low at g₀
  rw [BitVec.add_zero] at g₀
  change t.mem.readSize .q (p + (8 : Val)) = w.midLow at g₁
  change t.mem.readSize .q (p + (16 : Val)) = w.midHigh at g₂
  change t.mem.readSize .q (p + (24 : Val)) = w.high at g₃
  unfold fieldAt memoryWords
  rw [g₀, g₁, g₂, g₃]

theorem negate_frame_value {s out : Cpu}
    (mem : byteView out.mem = storeWords (byteView s.mem) (resultAddr s) (answer s)) :
    fieldAt out (resultAddr s) = Sub.reference (fieldAt s (leftAddr s)) (fieldAt s (rightAddr s)) := by
  rw [written_field mem]
  have value : ofLE (answer s).bytes =
      ofLE (Sub.reference (inputA s).bytes (inputB s).bytes) := by
    rw [Sub.reference_value, ofLE_words, ofLE_words, ofLE_words]
    exact final_arithmetic _ _
  exact (toLE_ofLE (answer s).bytes).symm.trans
    ((congrArg (EthLib.Base.ByteOrder.toLE 32) value).trans (toLE_ofLE _))

end Crypto.Ed25519.Verify.X86_64
