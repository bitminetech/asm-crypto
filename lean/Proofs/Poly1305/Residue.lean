import Proofs.Poly1305.Bounds
import Reference.Poly1305

namespace Crypto.Poly1305

open EthLib.Base.ByteOrder (ofLE toLE)

/-- Interpret a possibly short 16-byte block. High zero padding leaves
its little-endian value unchanged. -/
def blockValue (message : ByteArray) (i : Nat) : Nat :=
  let chunk := message.extract (16 * i) (16 * i + 16)
  ofLE (⟨chunk.data, rfl⟩ : Vector UInt8 chunk.size)

def rfcBlock (message : ByteArray) (i : Nat) : Nat :=
  blockValue message i + 256 ^ (message.extract (16 * i) (16 * i + 16)).size

def absorbStep (r h m : Nat) : Nat := ((h + m) * r) % modulus

def absorb (r h : Nat) (blocks : List Nat) : Nat :=
  blocks.foldl (absorbStep r) h

def paddedBlocks (message : ByteArray) (pad : Bool) : List Nat :=
  (List.range ((message.size + 15) / 16)).map fun i =>
    blockValue message i + if pad then 2 ^ 128 else 0

def rfcBlocks (message : ByteArray) : List Nat :=
  (List.range ((message.size + 15) / 16)).map (rfcBlock message)

theorem absorbStep_congr {r h h' m : Nat} (same : h % modulus = h' % modulus) :
    absorbStep r h m = absorbStep r h' m := by
  unfold absorbStep
  have sum : (h + m) % modulus = (h' + m) % modulus := by
    rw [Nat.add_mod h m modulus, Nat.add_mod h' m modulus, same]
  rw [Nat.mul_mod (h + m) r modulus, Nat.mul_mod (h' + m) r modulus, sum]

theorem absorb_congr {r h h' : Nat} (chunks : List Nat) (same : h % modulus = h' % modulus) :
    absorb r h chunks % modulus = absorb r h' chunks % modulus := by
  cases chunks with
  | nil => exact same
  | cons head tail =>
    change absorb r (absorbStep r h head) tail % modulus = absorb r (absorbStep r h' head) tail % modulus
    rw [absorbStep_congr same]

theorem absorb_append (r h : Nat) (a b : List Nat) :
    absorb r h (a ++ b) = absorb r (absorb r h a) b := by
  simp only [absorb, List.foldl_append]

theorem absorb_rfc (r : Nat) (message : ByteArray) :
    absorb r 0 (rfcBlocks message) =
      EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator r message := by
  unfold absorb rfcBlocks EthLib.Cryptography.ChaCha20Poly1305.poly1305Accumulator
  simp only [List.foldl_map]
  rfl

theorem multiplyFold_refines (h0 h1 h2 r0 r1 : Nat)
    (divisible : r1 % 4 = 0) :
    multiplyFold h0 h1 h2 r0 r1 % modulus =
      absorbStep (r0 + radix * r1) (limbs h0 h1 h2) 0 := by
  rw [multiplyFold_eq_mod _ _ _ _ _ divisible, absorbStep, Nat.add_zero]

end Crypto.Poly1305
