import Proofs.Ed25519ScalarReduce.Arithmetic
import Proofs.P256ModMul.Montgomery

namespace Crypto.Ed25519.ScalarReduce

open Crypto.P256.ModMul (Modulus radix)
open EthLib.Base.ByteOrder (ofLE toLE)

def negativeInverse : Nat := 0xD2B51DA312547E1B

def modulusWords : List Nat := [
  0x5812631A5CF5D3ED, 0x14DEF9DEA2F79CD6, 0, 0x1000000000000000,
  negativeInverse,
  0xD6EC31748D98951D, 0xC6EF5BF4737DCF70, 0xFFFFFFFFFFFFFFFE, 0x0FFFFFFFFFFFFFFF,
  0xA40611E3449C0F01, 0xD00E1BA768859347, 0xCEEC73D217F5BE65, 0x0399411B7C309A3D,
  0x2A9E49687B83A2DB, 0x278324E6AEF7F3EC, 0x8065DC6C04EC5B65, 0x0E530B773599CEC7
]

def encodeRecord : List UInt8 :=
  modulusWords.flatMap fun word => (toLE 8 word).toList

theorem modulus_record :
    encodeRecord = (toLE 32 order).toList ++ (toLE 8 negativeInverse).toList ++
      (toLE 32 (radix % order)).toList ++ (toLE 32 (radix ^ 2 % order)).toList ++
      (toLE 32 (radix ^ 3 % order)).toList := by
  decide +kernel

theorem modulus_valid : Modulus order negativeInverse :=
  ⟨by decide +kernel, by decide +kernel⟩

end Crypto.Ed25519.ScalarReduce
