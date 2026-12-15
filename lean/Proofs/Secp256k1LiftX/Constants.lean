import Proofs.Secp256k1LiftX.Schedule
import Proofs.Secp256k1LiftX.ByteView
import Proofs.P256PointLoad.WordMemory
import Proofs.P256ModMul.Montgomery

namespace Crypto.Secp256k1.LiftX

open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModMul (Modulus radix)
open Crypto.Kzg.FrFromDigest (digestWords)

def primeWords : Words := ⟨0xfffffffefffffc2f, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff⟩
theorem prime_value : primeWords.value = prime := by decide +kernel

def oneWords : Words := ⟨0x1000003d1, 0x0, 0x0, 0x0⟩
theorem one_value : oneWords.value = montgomery 1 := by decide +kernel

def encodingWords : Words := ⟨0x7a2000e90a1, 0x1, 0x0, 0x0⟩
theorem encoding_value : encodingWords.value = radix ^ 2 % prime := by decide +kernel

def sevenWords : Words := ⟨0x700001ab7, 0x0, 0x0, 0x0⟩
theorem seven_value : sevenWords.value = montgomery 7 := by decide +kernel

def exponentWords : Words := ⟨0xffffffffbfffff0c, 0xffffffffffffffff, 0xffffffffffffffff, 0x3fffffffffffffff⟩
theorem exponent_value : exponentWords.value = exponent := by decide +kernel

def plainWords : Words := ⟨0x1, 0x0, 0x0, 0x0⟩
theorem plain_value : plainWords.value = 1 := by decide +kernel

def zeroWords : Words := ⟨0x0, 0x0, 0x0, 0x0⟩
theorem zero_value : zeroWords.value = 0 := by decide +kernel

def inverseWord : BitVec 64 := 0xd838091dd2253531#64

theorem modulus_inverse : Modulus primeWords.value inverseWord.toNat := by
  constructor <;> decide +kernel

def coordinateNumber (m : Arm64.Memory) (p : BitVec 64) := (digestWords m (p + 1#64)).value

theorem reference_at_bytes (m : Arm64.Memory) (p : BitVec 64) :
    reference (bytesAt m p) = evaluate (UInt8.ofBitVec (m.read8 p)) (coordinateNumber m p) := by
  rw [scheduled_reference,tag_at,coordinate_at]
  rfl

end Crypto.Secp256k1.LiftX
