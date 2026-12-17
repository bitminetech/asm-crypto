import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLengthTrace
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

namespace Counts

open Crypto.BlsFp6Mul.RISCV64 (restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (view code_view)

private theorem clipBlockInputs (a : BlockInputs s b q) (sc : Crypto.Baseline.BorrowScope) :
    BlockInputs (view sc s) b q := by
  obtain ⟨headers,payload⟩ := clipped_input (sc := sc) a.headers a.payload
  exact ⟨headers,payload,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,
    a.dest,a.result,a.m,a.n⟩

private theorem clipLengthInputs (a : LengthInputs s b q) (sc : Crypto.Baseline.BorrowScope) :
    LengthInputs (view sc s) b q := by
  obtain ⟨headers,payload⟩ := clipped_input (sc := sc) a.headers a.payload
  exact ⟨headers,payload,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,
    a.dest,a.result,a.m,a.n⟩

theorem checkedA (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Valid q) (a : BlockInputs s b q) (pos : Located base .lengthA s) :
    ctx.Checked (Block.lengthA.trace s) (Block.lengthA.eval s) := by
  let sc := ownership b stk fixed
  let small := view sc s
  have ready := clipBlockInputs a sc
  obtain ⟨_,keep,dst⟩ := effectA a v pos ctx.rights
  obtain ⟨_,keep',dst'⟩ := effectA ready v pos ctx.rights.clipped
  have rom : (imageAt base .wrapper).CodeLoaded small.mem :=
    code_view ctx.code (fun j lt => ctx.held j lt)
  have clipped := restricted_scope sc s.mem
  have rights : Crypto.HMACSHA256.ARM64.ScopedPermissions sc small.mem :=
    ⟨clipped.read,clipped.exec,clipped.write⟩
  have path := Block.lengthA.replay (s := small) (base := base) pos rom (keep'.status.trans ctx.live)
  refine ctx.block pos (keep.status.trans ctx.live) ?_
  rw [sameA a ready rfl rfl (ctx.rights.header v.cellIndices (by simp [Buffers.shared]) 16 (by decide))
    (ctx.rights.clipped.header v.cellIndices (by simp [Buffers.shared]) 16 (by decide))
    (dst.trans dst'.symm) keep.stack keep'.stack]
  exact path.borrowed_accesses rights

#print axioms checkedA

theorem checkedB (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Valid q) (a : LengthInputs s b q) (pos : Located base .lengthB s) :
    ctx.Checked (Block.lengthB.trace s) (Block.lengthB.eval s) := by
  let sc := ownership b stk fixed
  let small := view sc s
  have ready := clipLengthInputs a sc
  obtain ⟨_,keep,dst⟩ := effectB a v pos ctx.rights
  obtain ⟨_,keep',dst'⟩ := effectB ready v pos ctx.rights.clipped
  have rom : (imageAt base .wrapper).CodeLoaded small.mem :=
    code_view ctx.code (fun j lt => ctx.held j lt)
  have clipped := restricted_scope sc s.mem
  have rights : Crypto.HMACSHA256.ARM64.ScopedPermissions sc small.mem :=
    ⟨clipped.read,clipped.exec,clipped.write⟩
  have path := Block.lengthB.replay (s := small) (base := base) pos rom (keep'.status.trans ctx.live)
  refine ctx.block pos (keep.status.trans ctx.live) ?_
  rw [sameB a ready rfl rfl (ctx.rights.header v.cells (by simp [Buffers.shared]) 16 (by decide))
    (ctx.rights.clipped.header v.cells (by simp [Buffers.shared]) 16 (by decide))
    (dst.trans dst'.symm) keep.stack keep'.stack]
  exact path.borrowed_accesses rights

#print axioms checkedB

theorem checkedC (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Valid q) (a : LengthInputs s b q) (pos : Located base .lengthC s) :
    ctx.Checked (Block.lengthC.trace s) (Block.lengthC.eval s) := by
  let sc := ownership b stk fixed
  let small := view sc s
  have ready := clipLengthInputs a sc
  obtain ⟨_,keep,dst⟩ := effectC a v pos ctx.rights
  obtain ⟨_,keep',dst'⟩ := effectC ready v pos ctx.rights.clipped
  have rom : (imageAt base .wrapper).CodeLoaded small.mem :=
    code_view ctx.code (fun j lt => ctx.held j lt)
  have clipped := restricted_scope sc s.mem
  have rights : Crypto.HMACSHA256.ARM64.ScopedPermissions sc small.mem :=
    ⟨clipped.read,clipped.exec,clipped.write⟩
  have path := Block.lengthC.replay (s := small) (base := base) pos rom (keep'.status.trans ctx.live)
  refine ctx.block pos (keep.status.trans ctx.live) ?_
  rw [sameC a ready rfl rfl (ctx.rights.header v.proofs (by simp [Buffers.shared]) 16 (by decide))
    (ctx.rights.clipped.header v.proofs (by simp [Buffers.shared]) 16 (by decide))
    (dst.trans dst'.symm) keep.stack keep'.stack]
  exact path.borrowed_accesses rights

#print axioms checkedC
end Counts
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
