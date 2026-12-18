import Reference.BlsMiller

set_option autoImplicit false
namespace Crypto.BlsMillerAdd

open BlsMiller (G1Xy G2Xy Result Step)
open EthLib.Cryptography.Bls (Fp Fp2 G2)

/-- The caller multiplies its accumulator by this line without squaring. -/
def chord (t : G2) (xq yq : Fp2) (xp yp : Fp) : Step :=
  let zz := t.z * t.z
  let n := yq * zz * t.z - t.y
  let d := (xq * zz - t.x) * t.z
  ⟨n * xq - d * yq, -(n * EthLib.Cryptography.Fp2.ofFp xp),
    d * EthLib.Cryptography.Fp2.ofFp yp, EthLib.Cryptography.Bls.G1.add t ⟨xq, yq, Fp2.one⟩⟩

def reference (t : BlsG2Neg.Point) (q : G2Xy) (p : G1Xy) : Result :=
  (chord (BlsG2Double.decode t) q.decode.1 q.decode.2 p.decode.1 p.decode.2).native

end Crypto.BlsMillerAdd
