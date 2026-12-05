import Reference.BlsG1Double
import Proofs.BlsFpNeg.Limbs

open Crypto.BlsG1Double
open Crypto.BlsG1Neg (Point)
open Crypto.BlsFpNeg (Words modulus)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

private def words (n : Nat) : Words :=
  ⟨BitVec.ofNat 64 n, BitVec.ofNat 64 (n >>> 64), BitVec.ofNat 64 (n >>> 128),
    BitVec.ofNat 64 (n >>> 192), BitVec.ofNat 64 (n >>> 256), BitVec.ofNat 64 (n >>> 320)⟩

private def montgomery (n : Nat) : Nat := n * 2^384 % modulus

private def jacobian (x y z : Nat) : Point :=
  ⟨(words (montgomery x)).bytes, (words (montgomery y)).bytes, (words (montgomery z)).bytes⟩

-- The curve contains (0,2). With Z=7, this is (0,2*7^3,7) in Jacobian form.
-- The output polynomial gives X'=0, Y'=-8Y⁴, and Z'=2YZ for X=0.
example : reference (jacobian 0 (2*7^3) 7) =
    (0, montgomery (modulus - 8*(2*7^3)^4), montgomery (2*(2*7^3)*7)) := by decide +kernel

-- The pinned Jacobian operation preserves coordinates when the input is infinity.
example : reference (jacobian 5 9 0) = (montgomery 5,montgomery 9,0) := by decide +kernel
