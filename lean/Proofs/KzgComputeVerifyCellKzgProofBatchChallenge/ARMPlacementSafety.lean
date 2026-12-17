import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMPlacementTrace
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.HMACSHA256.ARM64 (decodedEvents restore_code_events savedRegister)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

namespace Placement

open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restricted_exec restricted_read8)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.BlsFp12Mul.ARM64 (view code_view)

private theorem clipped (a : LengthInputs s b q) (sc : Crypto.Baseline.BorrowScope) :
    LengthInputs (view sc s) b q := by
  obtain ⟨headers,payload⟩ := clipped_input (sc := sc) a.headers a.payload
  exact ⟨headers,payload,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,
    a.dest,a.result,a.m,a.n⟩

theorem checked (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Ready q) (a : LengthInputs s b q) (pos : Located base .request s) :
    ctx.Checked (Block.request.trace s) (installed s) := by

  let sc := ownership b stk fixed
  let small := view sc s
  have ready := clipped a sc

  have p := permissions v ctx.rights
  have d := permissions v ctx.rights.clipped
  have rom : (imageAt base .wrapper).CodeLoaded small.mem :=
    code_view ctx.code (fun j lt => ctx.held j lt)
  have sub := restricted_scope sc s.mem
  have rights : Crypto.HMACSHA256.ARM64.ScopedPermissions sc small.mem :=
    ⟨sub.read,sub.exec,sub.write⟩
  have path := Block.request.replay (s := small) (base := base) pos rom
    ((ready.start v d).1.status.trans ctx.live)
  refine ctx.block pos ((a.start v p).1.status.trans ctx.live) ?_
  rw [trace_same a ready rfl rfl p d]
  exact path.borrowed_accesses rights
#print axioms checked
end Placement
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
