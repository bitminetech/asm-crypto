import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHeaderAccess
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

open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restricted_read8 restricted_exec)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_read caller_region_write)

open Crypto.BlsFp12Mul.ARM64 (view code_view)

namespace GuardTrace

theorem verified (ctx : IndexMark.Context base b (stack s) fixed s)
    (a : EntryData s b q fixed) (pos : Located base .entry s) :
    ctx.Checked (Block.entry.trace s) (afterGuard s) := by
  let sc := ownership b (stack s) fixed
  let small := view sc s
  have ready := a.clipped ctx.rights
  have rom : (imageAt base .wrapper).CodeLoaded small.mem :=
    code_view ctx.code (fun j lt => ctx.held j lt)
  have alive {u : State} (c : EntryData u b q fixed) (live : u.status = .Running) :
      (Block.entry.eval u).status = .Running := by
    obtain ⟨capture,kept,_⟩ := entry_decision c.arguments c.regions.toValid c.save
    exact (c.opened capture kept).status.trans live
  have clipped := restricted_scope sc s.mem
  have rights : Crypto.HMACSHA256.ARM64.ScopedPermissions sc small.mem :=
    ⟨clipped.read,clipped.exec,clipped.write⟩
  have path := Block.entry.replay (s := small) (base := base) pos rom (alive ready ctx.live)
  refine ctx.block pos (alive a ctx.live) ?_
  rw [trace_same a ready rfl rfl]
  exact path.borrowed_accesses rights

#print axioms verified
end GuardTrace
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
