import Proofs.Ed25519PublicKey.PointArithmetic
import Proofs.HMACSHA256.ARM64Memory
import Proofs.X25519Add.ARM64Serial

namespace Crypto.Ed25519.PublicKey

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.X25519.Add (Words)
open Crypto.X25519.Add.ARM64 (readWords)

def neutralWordValue (i : Nat) : BitVec 64 := if i = 4 ∨ i = 8 then 1#64 else 0#64

def neutralCoordinateWords (i : Nat) : Words :=
  ⟨neutralWordValue (4 * i), neutralWordValue (4 * i + 1), neutralWordValue (4 * i + 2), neutralWordValue (4 * i + 3)⟩

theorem neutralWritten_coordinate (m : Arm64.Memory) (base : BitVec 64) (i : Fin 4) :
    readWords (writeWords m base neutralWordValue 16) (base + BitVec.ofNat 64 (32 * i.val)) =
      neutralCoordinateWords i.val := by
  have word (j : Fin 4) :
      (writeWords m base neutralWordValue 16).read64 (base + BitVec.ofNat 64 (32 * i.val) +
        BitVec.ofNat 64 (8 * j.val)) = neutralWordValue (4 * i.val + j.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * i.val + 8 * j.val = 8 * (4 * i.val + j.val) by omega]
    exact writeWords_word m base neutralWordValue 16 _ (by have := i.isLt; have := j.isLt; omega) (by decide)
  change (⟨(writeWords m base neutralWordValue 16).read64 (base + BitVec.ofNat 64 (32 * i.val)),
    (writeWords m base neutralWordValue 16).read64 (base + BitVec.ofNat 64 (32 * i.val) + 8#64),
    (writeWords m base neutralWordValue 16).read64 (base + BitVec.ofNat 64 (32 * i.val) + 16#64),
    (writeWords m base neutralWordValue 16).read64 (base + BitVec.ofNat 64 (32 * i.val) + 24#64)⟩ : Words) =
      neutralCoordinateWords i.val
  have zero := word 0
  change (writeWords m base neutralWordValue 16).read64 (_ + 0#64) = _ at zero
  rw [BitVec.add_zero] at zero
  have one := word 1
  have two := word 2
  have three := word 3
  change (writeWords m base neutralWordValue 16).read64 (_ + 8#64) = _ at one
  change (writeWords m base neutralWordValue 16).read64 (_ + 16#64) = _ at two
  change (writeWords m base neutralWordValue 16).read64 (_ + 24#64) = _ at three
  rw [zero, one, two, three]
  rfl

theorem neutralWords_reference :
    (⟨(neutralCoordinateWords 0).bytes, (neutralCoordinateWords 1).bytes,
      (neutralCoordinateWords 2).bytes, (neutralCoordinateWords 3).bytes⟩ : PointWords).point = neutral := by
  decide +kernel

end Crypto.Ed25519.PublicKey
