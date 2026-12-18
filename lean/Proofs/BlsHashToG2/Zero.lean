import Proofs.BlsHashToG2.Fields
import Proofs.BlsFp2SignBit.Arithmetic

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 850000

namespace Crypto.BlsHashToG2

open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion stackRegion_valid stackRegion_slice)
open Crypto.BlsG2Double (readPoint pointRegion)
open Crypto.BlsXmd.ARM64 (Same)

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2SignBit (zero_reduce)
open EthLib.Cryptography.Bls (G1 G2)

def zWord (m : Arm64.Memory) (p : Address) :=
  (readWords m (p+192#64)).orReduce ||| (readWords m (p+240#64)).orReduce

theorem zWord_zero {m : Arm64.Memory} {p : Address} {q : G2}
    (canonical : BlsG2Mul.Canonical m p)
    (matchPoint : G1.projectiveEq (BlsG2Double.decode (readPoint m p)) q = true) :
    zWord m p = 0#64 ↔ q.isInfinity = true := by
  rw [← (affine _ _ matchPoint).1, infinity canonical, decide_eq_true_eq,
    zWord,BitVec.or_eq_zero_iff]
  exact and_congr (zero_reduce _) (zero_reduce _)

#print axioms zWord_zero

end Crypto.BlsHashToG2
