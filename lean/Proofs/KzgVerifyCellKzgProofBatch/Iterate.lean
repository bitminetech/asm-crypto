import Proofs.KzgVerifyCellKzgProofBatch.Validation

set_option autoImplicit false
namespace Crypto.Kzg.VerifyCellKzgProofBatch

inductive Rows where
  | commitments | cells | proofs
  deriving DecidableEq

structure RowSite where
  start : Nat
  increment : Nat
  stop : Nat

namespace RowSite

def exitDelta (s : RowSite) := BitVec.ofNat 64 s.stop - BitVec.ofNat 64 s.start
def backDelta (s : RowSite) := BitVec.ofNat 64 s.start - BitVec.ofNat 64 s.increment

theorem exit (s : RowSite) (p : BitVec 64) :
    p + BitVec.ofNat 64 s.start + s.exitDelta = p + BitVec.ofNat 64 s.stop := by
  unfold exitDelta
  bv_omega

theorem back (s : RowSite) (p : BitVec 64) :
    p + BitVec.ofNat 64 s.increment + s.backDelta = p + BitVec.ofNat 64 s.start := by
  unfold backDelta
  bv_omega

end RowSite
end Crypto.Kzg.VerifyCellKzgProofBatch
