import Reference.BlsFp6MulEthLib
import Reference.BlsG2Neg
import EthLib.Cryptography.Bls.Compress

set_option autoImplicit false
namespace Crypto.BlsG2Uncompress

open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsG2Neg (Point)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fp2 G2)

abbrev Input := Vector UInt8 96

/-- The core ABI stores the constant coefficient before the coefficient of u. -/
def coordinate (a : Fp2) : Element :=
  ⟨toLE 48 (fromFp a.c0), toLE 48 (fromFp a.c1)⟩

def encodePoint (p : G2) : Point :=
  ⟨coordinate p.x, coordinate p.y, coordinate p.z⟩

/-- Accept exactly the compressed forms admitted by the pinned EthLib parser. -/
def reference (bytes : Input) : Option Point :=
  (G2.uncompress bytes).toOption.map encodePoint

def status (bytes : Input) : BitVec 64 :=
  if (reference bytes).isSome then 0 else 10

end Crypto.BlsG2Uncompress
