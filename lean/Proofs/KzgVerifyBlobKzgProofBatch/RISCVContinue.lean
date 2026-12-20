import Proofs.KzgVerifyBlobKzgProofBatch.RISCVFailurePath
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcTrace

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)

def nextPC : Check → Nat
  | .commitment => 198
  | .parse => Calculate.offset false
  | .proof => (rvSite .validate).backOffset

theorem passed {p : Placement} (profile : p ∈ riscvShaCalls) (k : Check) (s : CPU)
    (base : Addr) (pc : s.pc = base + BitVec.ofNat 64 (rvFailure k).pc)
    (code : Placed.Installed p base s) (entry : CodeGrants (Calls.bytes p) base s)
    (ok : s.reg 10 = 0) :
    Path p base s [[.fetch s.pc 4]] {s with pc := base + BitVec.ofNat 64 (nextPC k)} := by
  have path : Path p base s (observations ((test k).map lower) s) (execute (test k) s) :=
    Placed.fragment_replay (placed k profile).1 pc code entry (by exact ⟨rfl,trivial⟩)
  rw [gate_log,gate,ok,if_pos rfl,pc,BitVec.add_assoc] at path
  rw [pc]
  cases k <;> exact path

#print axioms passed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Reject
