import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHashPair
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.HashEntry

open Crypto.Baseline (Address Region CallAccess)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (observedAccessEvent)
open Crypto.Kzg.FrFromDigest.ARM64 (encode)

variable {base : Address} {image : Image}

theorem guard_scope (c : Enough image base) : c.body.scope = entryScope image c.toEntry := by
  exact c.borrow

variable {c : Enough image base} {env : c.Environment} {fp : BitVec 32}
    {events : List Crypto.ARM64.Imported.InstructionObservation} {out : Arm64.State}
    (run : Run c env fp events out)
include run

theorem hash_bytes :
    encode (readLimbs out.mem (c.cpu.readReg64 .x2)) =
      CellChallenge.referenceBytes c.args.commitments c.args.entries := by
  rw [CellChallenge.ethLib_bytes]
  exact run.result.value

theorem outer_access {b : Buffers} {stack : Region} {fixed : Region → Prop}
    (route : Delegated (ownership b stack fixed) (entryScope image c.toEntry)) :
    ∀ e ∈ events, CallAccess (ownership b stack fixed) (observedAccessEvent e) := by
  rw [← guard_scope c] at route
  exact fun e he => route.widen (run.allowed e he)

#print axioms guard_scope
#print axioms hash_bytes
#print axioms outer_access
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.HashEntry
