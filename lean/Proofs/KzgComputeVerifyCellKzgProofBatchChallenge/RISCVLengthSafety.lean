import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLengthTrace
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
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

namespace Counts

open Crypto.BlsFp6Mul.RISCV64 (view restricted_scope restricted_exec restricted_read8)
open Crypto.ARM64.Imported (allPerm_true_iff)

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

private theorem dataA (h : AccessRights b stk fixed s) (v : b.Valid q) (a : BlockInputs s b q) :
    DataGrants Block.lengthA.code s := by
  have ok := h.header v.cellIndices (by simp [Buffers.shared]) 16 (by decide)
  have align : (b.cellIndices.region.base + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    change (b.cellIndices.region.base.toNat + 16) % 2^64 % 8 = 0
    have := v.cellIndices.aligned
    omega
  rw [Block.code,sizeA_bytes,matchA_bytes]
  refine ⟨rfl,?_,rfl,trivial⟩
  change ((Access.read (((s.advance 2).put 22#5 (s.reg 22#5 + 8#64)).reg 19#5 + 16#64) .double).permitted s.mem && true) = true
  simp (config := {decide := true}) only [reg_put,reg_advance,if_false,a.cellIndices,Bool.and_true]
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,align,beq_self_eq_true,Bool.true_and]
  exact ok

theorem checkedA (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Valid q) (a : BlockInputs s b q) (pos : Located base .lengthA s) :
    ctx.Checked (Block.lengthA.trace s) (Block.lengthA.eval s) := by
  let sc := ownership b stk fixed
  let small := view sc s
  have ready := clipBlockInputs a sc
  have exec : CodeGrants riscvInstructions base small :=
    ⟨ctx.exec.align,(restricted_exec (scope := sc) (m := s.mem)
      (fun i hi => ctx.held i (by omega))).trans ctx.exec.executable⟩
  have rom : Loaded (images base) small.mem := by
    constructor
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (restricted_read8 sc s.mem _)).trans (ctx.code.bytes r i hi)
    · intro r i hi
      have p := (allPerm_true_iff _ _ _ _).mp exec.executable i hi
      change (small.mem.perm (base + BitVec.ofNat 64 i)).x = true at p
      change ((_ && !(small.mem.perm (base + BitVec.ofNat 64 i)).x) = false)
      rw [p];simp

  have path := Block.lengthA.replay (s := small) (base := base) pos rom exec (dataA ctx.rights.clipped v ready)
  refine ctx.block pos (dataA ctx.rights v a) ?_
  rw [sameA a ready rfl]
  exact path.borrowed_accesses (restricted_scope sc s.mem)

#print axioms checkedA

private theorem dataB (h : AccessRights b stk fixed s) (v : b.Valid q) (a : LengthInputs s b q) :
    DataGrants Block.lengthB.code s := by
  have ok := h.header v.cells (by simp [Buffers.shared]) 16 (by decide)
  have align : (b.cells.region.base + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    change (b.cells.region.base.toNat + 16) % 2^64 % 8 = 0
    have := v.cells.aligned
    omega
  rw [Block.code,sizeB_bytes,matchB_bytes]
  refine ⟨?_,rfl,trivial⟩
  change ((Access.read (s.reg 20#5 + 16#64) .double).permitted s.mem && true) = true
  rw [a.cells,Bool.and_true]
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,align,beq_self_eq_true,Bool.true_and]
  exact ok

theorem checkedB (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Valid q) (a : LengthInputs s b q) (pos : Located base .lengthB s) :
    ctx.Checked (Block.lengthB.trace s) (Block.lengthB.eval s) := by
  let sc := ownership b stk fixed
  let small := view sc s
  have ready := clipLengthInputs a sc
  have exec : CodeGrants riscvInstructions base small :=
    ⟨ctx.exec.align,(restricted_exec (scope := sc) (m := s.mem)
      (fun i hi => ctx.held i (by omega))).trans ctx.exec.executable⟩
  have rom : Loaded (images base) small.mem := by
    constructor
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (restricted_read8 sc s.mem _)).trans (ctx.code.bytes r i hi)
    · intro r i hi
      have p := (allPerm_true_iff _ _ _ _).mp exec.executable i hi
      change (small.mem.perm (base + BitVec.ofNat 64 i)).x = true at p
      change ((_ && !(small.mem.perm (base + BitVec.ofNat 64 i)).x) = false)
      rw [p];simp

  have path := Block.lengthB.replay (s := small) (base := base) pos rom exec (dataB ctx.rights.clipped v ready)
  refine ctx.block pos (dataB ctx.rights v a) ?_
  rw [sameB a ready rfl]
  exact path.borrowed_accesses (restricted_scope sc s.mem)

#print axioms checkedB

private theorem dataC (h : AccessRights b stk fixed s) (v : b.Valid q) (a : LengthInputs s b q) :
    DataGrants Block.lengthC.code s := by
  have ok := h.header v.proofs (by simp [Buffers.shared]) 16 (by decide)
  have align : (b.proofs.region.base + 16#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_add]
    change (b.proofs.region.base.toNat + 16) % 2^64 % 8 = 0
    have := v.proofs.aligned
    omega
  rw [Block.code,sizeC_bytes,matchC_bytes]
  refine ⟨?_,rfl,trivial⟩
  change ((Access.read (s.reg 21#5 + 16#64) .double).permitted s.mem && true) = true
  rw [a.proofs,Bool.and_true]
  simp only [Access.permitted,Crypto.RISCV64.Width.bytes,align,beq_self_eq_true,Bool.true_and]
  exact ok

theorem checkedC (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Valid q) (a : LengthInputs s b q) (pos : Located base .lengthC s) :
    ctx.Checked (Block.lengthC.trace s) (Block.lengthC.eval s) := by
  let sc := ownership b stk fixed
  let small := view sc s
  have ready := clipLengthInputs a sc
  have exec : CodeGrants riscvInstructions base small :=
    ⟨ctx.exec.align,(restricted_exec (scope := sc) (m := s.mem)
      (fun i hi => ctx.held i (by omega))).trans ctx.exec.executable⟩
  have rom : Loaded (images base) small.mem := by
    constructor
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (restricted_read8 sc s.mem _)).trans (ctx.code.bytes r i hi)
    · intro r i hi
      have p := (allPerm_true_iff _ _ _ _).mp exec.executable i hi
      change (small.mem.perm (base + BitVec.ofNat 64 i)).x = true at p
      change ((_ && !(small.mem.perm (base + BitVec.ofNat 64 i)).x) = false)
      rw [p];simp

  have path := Block.lengthC.replay (s := small) (base := base) pos rom exec (dataC ctx.rights.clipped v ready)
  refine ctx.block pos (dataC ctx.rights v a) ?_
  rw [sameC a ready rfl]
  exact path.borrowed_accesses (restricted_scope sc s.mem)

#print axioms checkedC
end Counts
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
