import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLeaveTrace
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

open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.HMACSHA256.ARM64 (decodedEvents restore_code_events savedRegister)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

namespace ReturnSite

open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restricted_read64 restricted_read restrictMem)
open Crypto.BlsFp12Mul.ARM64 (view code_view)

theorem verified (ctx : IndexMark.Context base b (stack s) fixed u)
    (a : EntryData s b q fixed) (h : FinishReady s u) (pos : Located base (.leave site) u) :
    ctx.Checked ((Block.leave site).trace u) ((Block.leave site).eval u) := by
  let sc := ownership b (stack s) fixed
  let small := view sc u
  have ready : FinishReady s small := by
    refine ⟨h.stack,h.aligned,?_,fun i => (restricted_read64 _ _ _).trans (h.saved i)⟩
    intro i
    change (restrictMem sc u.mem).canRead (u.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [restricted_read (fun j hj => by
      rw [BitVec.add_assoc,← BitVec.ofNat_add,h.stack]
      refine .inr (.inl (a.spill_inside _ (caller_region_contains_offset _ a.spill_valid _ ?_)))
      change 8 * i.val + j < 96
      have := i.isLt
      omega)]
    exact h.readable i
  have rom : (imageAt base .wrapper).CodeLoaded small.mem :=
    code_view ctx.code (fun j lt => ctx.held j lt)
  have alive : ((Block.leave site).eval u).status = .Running :=
    (site.returned h).2.2.2.1.trans ctx.live
  have subLive : ((Block.leave site).eval small).status = .Running :=
    (site.returned ready).2.2.2.1.trans ctx.live
  have clipped := restricted_scope sc u.mem
  have rights : Crypto.HMACSHA256.ARM64.ScopedPermissions sc small.mem :=
    ⟨clipped.read,clipped.exec,clipped.write⟩
  have path := (Block.leave site).replay (s := small) (base := base) pos rom subLive
  refine ctx.block pos alive ?_
  rw [site.trace_same h ready rfl rfl rfl]
  exact path.borrowed_accesses rights

#print axioms verified
end ReturnSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
