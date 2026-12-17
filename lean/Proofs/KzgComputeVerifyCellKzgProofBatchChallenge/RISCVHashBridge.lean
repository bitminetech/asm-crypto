import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVHashPair
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.HashData

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry

open Crypto.Baseline (Address Region CallAccess)
open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)
open Crypto.RISCV64.SailPort (Machine)

variable {base : Address} {image : Image}

theorem guard_scope (c : Enough image base) : c.scope = invocationScope image base c.toEntry := by
  have h := guard_ready c.cpu
  have sf : frame (guarded c.cpu) = frame c.cpu := by unfold frame; rw [h.stack]
  change CellChallenge.scope c.request (codeRegions image (base + 64#64) ((guarded c.cpu).reg 12#5))
    ((guarded c.cpu).reg 10#5) ((guarded c.cpu).reg 12#5) (frame (guarded c.cpu)) = _
  rw [sf,h.result,h.work]
  rfl

variable {c : Enough image base} {env : c.Environment}
    {events : List (List Crypto.RISCV64.Access)} {out : (Crypto.RISCV64.CPU × Machine)}
    (run : Run c env events out)
include run

theorem hash_bytes :
    encode (readLimbs out.1.mem (c.cpu.reg 12#5)) =
      CellChallenge.referenceBytes c.args.commitments c.args.entries := by
  rw [CellChallenge.ethLib_bytes]
  exact run.result.value

theorem outer_access {b : Buffers} {stack : Region} {fixed : Region → Prop}
    (route : Delegated (ownership b stack fixed) (invocationScope image base c.toEntry)) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess (ownership b stack fixed) (Crypto.RISCV64.memoryEvent a) := by
  rw [← guard_scope c] at route
  exact fun e he a ha => route.widen (run.allowed e he a ha)

#print axioms guard_scope
#print axioms hash_bytes
#print axioms outer_access
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64.HashEntry
