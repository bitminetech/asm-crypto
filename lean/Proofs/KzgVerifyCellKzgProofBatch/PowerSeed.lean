import Proofs.KzgVerifyCellKzgProofBatch.Powers
import Proofs.KzgVerifyBlobKzgProofBatch.WeightSeed

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Powers

open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.HMACSHA256.ARM64 (writeWords)
open EthLib.Cryptography.Bls (Fr)
open VerifyBlobKzgProofBatch.Weights (Literal)
open BatchInverse (Stored residue scalar_same)
open Table (Room)

variable {l : Layout} {v : Input} {k : Stack} {m t n : Arm64.Memory} {x : Fr} {src : Address}

theorem base (l : Layout) (v : Input) : (cell l v 0).base = (Columns.area l v 5).base := by
  simp [cell,BatchInverse.slot,Crypto.HMACSHA256.regionSlice]

theorem inside (r : Room l v k) (pos : 0 < v.commitments.size) :
    Within (cell l v 0) (l.scratch v) :=
  fun q hit => (Columns.usable r.space.valid r.ready 5 (by decide)).inside q
    ((location r pos).2.1 q hit)

theorem free (r : Room l v k) (pos : 0 < v.commitments.size)
    (lit : Literal m src (l.scratch v)) : (copyRegion src 4).Disjoint (cell l v 0) :=
  fun q hit => lit.apart q ⟨hit.1,inside r pos q hit.2⟩

theorem Progress.seed (h : Progress l v x 0 m) (r : Room l v k) (pos : 0 < v.commitments.size)
    (lit : Literal m src (l.scratch v)) (put : Stored (cell l v 0) m t (residue m src))
    (keep : ∀ q, (l.scratch v).Contains q → n.cells q = t.cells q) :
    Progress l v x 1 n := by
  apply h.step r pos (fun q hit away => (keep q hit).trans (put.frame q away))
  rw [VerifyBlobKzgProofBatch.first_power]
  exact (scalar_same (location r pos).1 rfl (fun q hit => keep q (inside r pos q hit))).trans
    (put.result.trans lit.value)

theorem Progress.copy (h : Progress l v x 0 m) (r : Room l v k) (pos : 0 < v.commitments.size)
    (lit : Literal m src (l.scratch v))
    (put : t = writeWords m (cell l v 0).base (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i))) 4)
    (keep : ∀ q, (l.scratch v).Contains q → n.cells q = t.cells q) :
    Progress l v x 1 n := by
  subst t
  exact h.seed r pos lit (BatchInverse.stored_copy _ _ (location r pos).1 rfl _) keep

#print axioms base
#print axioms inside
#print axioms free
#print axioms Progress.seed
#print axioms Progress.copy
end Crypto.Kzg.VerifyCellKzgProofBatch.Powers
