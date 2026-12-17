import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestImage
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.ARM64.Image}

open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.ComputeChallenge.ARM64 (nested)
namespace DigestArgs.Sent
variable (a : Sent r entries tick x y v) (m : DigestImage r image)

theorem delegate :
    Delegated (ownership b (stack r.start) fixed) (a.ready m).body.scope := by
  rw [HashEntry.guard_scope]
  exact (a.admitted m).grants (a.nested_frame m)

noncomputable def child (k : Nat) : (a.ready m).Environment :=
  nested r.env k (a.delegate m)

theorem paired {kb : Nat} (other : Sent d entries kb z t w) (ri : DigestImage d image)
    (level : r.top = d.top) (fp fq : BitVec 32) (la lb : Nat) :
    ∃ es u o, HashEntry.Run (a.ready m) (a.child m la) fp es u ∧
      HashEntry.Run (other.ready ri) (other.child ri lb) fq es o := by
  have eq : r.start.sp = d.start.sp := by unfold Runtime.top at level;bv_omega
  have level' : y.cpu.sp = t.cpu.sp := by rw [a.launch.frame.level,other.launch.frame.level,eq]
  have same := (a.admitted m).same (other.admitted ri) level'
    (a.launch.link.trans other.launch.link.symm)
  apply HashEntry.scheduled_pair
  exact same

#print axioms delegate
#print axioms paired
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
