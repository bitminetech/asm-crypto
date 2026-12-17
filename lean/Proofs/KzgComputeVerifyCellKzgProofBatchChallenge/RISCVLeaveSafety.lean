import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLeaveTrace
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

open private restore_grants from Proofs.KzgComputeChallenge.RISCVFinish
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

open Crypto.X25519.Invert.RISCV64 (observations DataGrants)
open Crypto.Kzg.FrInverse.RISCV64 (restored_frame_observations)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.RISCV64 (Access memoryEvent)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

namespace ReturnSite

open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read64 restricted_read8 restricted_exec restricted_read)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_read)

private theorem data (site : ReturnSite) (a : EntryData s b q fixed) (h : FinishReady s u)
    (read : ∀ p, (spill s).Contains p → u.mem.canRead p 1 = true) : DataGrants site.code u := by
  have words (i : Fin 13) :
      (Access.read (u.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) .double).permitted u.mem = true := by
    have granted := caller_region_read u.mem _ a.spill_valid read (8 * i.val) 8
      (by change 8 * i.val + 8 ≤ 112; have := i.isLt; omega)
    have aligned : (u.reg 2#5 + BitVec.ofNat 64 (8 * i.val)).toNat % 8 = 0 := by
      rw [h.stack,BitVec.toNat_add, BitVec.toNat_sub_of_le (by
        change 112 ≤ (s.reg 2#5).toNat; have := a.enough; omega),BitVec.toNat_ofNat]
      change ((s.reg 2#5).toNat - 112 + 8 * i.val % 2 ^ 64) % 2 ^ 64 % 8 = 0
      have := a.aligned
      omega
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes,aligned,beq_self_eq_true,Bool.true_and]
    rw [h.stack]; exact granted
  have same := (site.prepare h).1.stack.trans h.stack.symm
  have mem := (site.prepare h).2.1
  have tail : DataGrants finish (site.prepared u) := by
    rw [finish_code]
    apply restore_grants Crypto.Kzg.FrInverse.RISCV64.saved.zipIdx _ (by decide +kernel)
    intro pair member
    rw [same,mem]
    exact words ⟨pair.2,(show ∀ q ∈ Crypto.Kzg.FrInverse.RISCV64.saved.zipIdx, q.2 < 13 from
      (by decide +kernel)) pair member⟩
  rw [site.split_code]
  cases site <;> first | exact tail | exact ⟨rfl,tail⟩

theorem verified (ctx : IndexMark.Context base b (stack s) fixed u)
    (a : EntryData s b q fixed) (h : FinishReady s u) (pos : Located base (.leave site) u) :
    ctx.Checked ((Block.leave site).trace u) ((Block.leave site).eval u) := by
  let sc := ownership b (stack s) fixed
  let small := view sc u
  have ready : FinishReady s small :=
    ⟨h.stack,h.link,fun i => (restricted_read64 _ _ _).trans (h.saved i)⟩
  have exec : CodeGrants riscvInstructions base small :=
    ⟨ctx.exec.align,(restricted_exec (scope := sc) (m := u.mem)
      (fun i hi => ctx.held i (by omega))).trans ctx.exec.executable⟩
  have rom : Loaded (images base) small.mem := by
    constructor
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (restricted_read8 sc u.mem _)).trans (ctx.code.bytes r i hi)
    · intro r i hi
      have p := (allPerm_true_iff _ _ _ _).mp exec.executable i hi
      change (small.mem.perm (base + BitVec.ofNat 64 i)).x = true at p
      change ((_ && !(small.mem.perm (base + BitVec.ofNat 64 i)).x) = false)
      rw [p];simp
  have held : ∀ p, (spill s).Contains p → sc.protected p := fun p hit => .inr (.inl (a.spill_inside p hit))
  have read := fun p hit => ctx.rights.read p (held p hit)
  have grants := site.data a ready (fun p hit =>
    Crypto.BlsFp12Mul.ARM64.restrict_byte_read (held p hit) (read p hit))
  have path := (Block.leave site).replay (s := small) (base := base) pos rom exec grants
  refine ctx.block pos (site.data a h read) ?_
  rw [site.trace_same h ready rfl rfl]
  exact path.borrowed_accesses (restricted_scope sc u.mem)

#print axioms verified
end ReturnSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
