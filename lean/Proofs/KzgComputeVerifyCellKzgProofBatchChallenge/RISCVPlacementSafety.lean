import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVPlacementTrace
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

namespace Placement

open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restricted_exec restricted_read8)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.BlsFp6Mul.RISCV64 (view)

private theorem clipped (a : LengthInputs s b q) (sc : Crypto.Baseline.BorrowScope) :
    LengthInputs (view sc s) b q := by
  obtain ⟨headers,payload⟩ := clipped_input (sc := sc) a.headers a.payload
  exact ⟨headers,payload,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,
    a.dest,a.result,a.m,a.n⟩

open Crypto.RISCV64 (Width)
private theorem permitted_write (m : Arm64.Memory) (a v p : Address) :
    (Access.write p .double).permitted (m.write64 a v) =
      (Access.write p .double).permitted m := by simp [Access.permitted]

private theorem data (h : AccessRights b stk fixed s) (v : b.Ready q) (a : LengthInputs s b q) :
    DataGrants Block.request.code s := by
  have header {l : ListBuffer} {w n : Nat} (ok : l.Valid w n) (hit : l.region ∈ b.shared) :
      (Access.read (l.region.base + 8#64) .double).permitted s.mem = true := by
    change ((_ == 0) && s.mem.canRead _ 8) = true
    rw [Bool.and_eq_true,beq_iff_eq]
    refine ⟨?_,h.header ok hit 8 (by decide)⟩
    change (l.region.base + 8#64).toNat % 8 = 0
    rw [BitVec.toNat_add]
    change (l.region.base.toNat + 8) % 2^64 % 8 = 0
    have := ok.aligned
    omega
  obtain ⟨valid,align,sub⟩ := v.slices (r := b.request) (by simp [Buffers.localReads])
  have store (off : Nat) (even : off % 8 = 0) (fits : off + 8 ≤ 56) :
      (Access.write (b.request.base + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    change ((_ == 0) && s.mem.canWrite _ 8) = true
    rw [Bool.and_eq_true,beq_iff_eq]
    refine ⟨?_,h.store valid (fun p hit => .inr (.inl (sub p hit))) off fits⟩
    change (b.request.base + BitVec.ofNat 64 off).toNat % 8 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have first : (Access.write b.request.base .double).permitted s.mem = true := by
    simpa using store 0 (by decide) (by decide)
  have reg_write (t : CPU) (m : Arm64.Memory) (r : Reg) : (t.write m).reg r = t.reg r := rfl
  rw [Block.code,request_bytes]
  simp (config := {decide := true}) [DataGrants,requestOps,
    Crypto.X25519.Invert.RISCV64.scalar,Op.accesses,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.scalar,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,reg_advance,reg_put,Width.store,
    a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,a.dest,
    reg_write,permitted_write,first]
  exact ⟨header v.commitments (by simp [Buffers.shared]),
    header v.commitmentIndices (by simp [Buffers.shared]),
    header v.cellIndices (by simp [Buffers.shared]),
    header v.cells (by simp [Buffers.shared]),
    header v.proofs (by simp [Buffers.shared]),
    store 8 (by decide) (by decide),
    store 16 (by decide) (by decide),
    store 24 (by decide) (by decide),
    store 32 (by decide) (by decide),
    store 40 (by decide) (by decide),
    store 48 (by decide) (by decide)⟩

theorem checked (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Ready q) (a : LengthInputs s b q) (pos : Located base .request s) :
    ctx.Checked (Block.request.trace s) (installed s) := by

  let sc := ownership b stk fixed
  let small := view sc s
  have ready := clipped a sc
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


  have path := Block.request.replay (s := small) (base := base) pos rom exec (data ctx.rights.clipped v ready)
  refine ctx.block pos (data ctx.rights v a) ?_
  rw [trace_same a ready rfl]
  exact path.borrowed_accesses (restricted_scope sc s.mem)
#print axioms checked
end Placement
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
