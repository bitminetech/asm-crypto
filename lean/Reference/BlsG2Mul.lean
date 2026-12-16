import Reference.BlsG2Double

namespace Crypto.BlsG2Mul
open EthLib.Cryptography.Bls (Fp2 G1 G2)

/-- One constant-trace round. Each round doubles and adds a masked base point. -/
def round (k bit : Nat) (p acc : G2) : G2 :=
  G1.add acc.double (if k.testBit bit then p else G1.zero)

def run (k : Nat) (p : G2) : Nat → G2 → G2
  | 0, acc => acc
  | n + 1, acc => run k p n (round k n p acc)

/-- The reference for the exact Jacobian coordinates emitted by the core. -/
def reference (k : Nat) (p : G2) : G2 := G1.add (run k p 256 G1.zero) G1.zero

/-- EthLib scalar multiplication, with the projective equality used by the caller. -/
def agrees (k : Nat) (p out : G2) := G1.projectiveEq out (G1.mulNat p k) = true

end Crypto.BlsG2Mul
