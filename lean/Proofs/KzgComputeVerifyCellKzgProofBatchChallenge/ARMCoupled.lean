import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexReplay
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMNestedReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority BorrowScope)

/-- The scheduled result agrees with the serial result on the modelled
processor and on all bytes protected from environmental writes. -/
structure Coupled (sc : BorrowScope) (s u : State) : Prop where
  pc : u.pc = s.pc
  stack : u.sp = s.sp
  status : u.status = s.status
  regs : ∀ r, u.readReg64 r = s.readReg64 r
  fixed : FixedCPU s u
  cell : ∀ p, sc.protected p → u.mem.cells p = s.mem.cells p

namespace Coupled
variable {s u : State} {sc : BorrowScope} {b : Buffers} {q : Request}
  {fixed : Region → Prop} {stk : Region} {k : Nat}

theorem of_projection (proj : CPUProjection s = CPUProjection u)
    (cells : SameCellsOn sc.protected s.mem u.mem) : Coupled sc s u := by
  have reg (r : Reg) : u.readReg64 r = s.readReg64 r := by
    simpa only [projection_read64] using (congrArg (·.readReg64 r) proj).symm
  exact ⟨(congrArg State.pc proj).symm,(congrArg State.sp proj).symm,
    (congrArg State.status proj).symm,reg,⟨reg _,(congrArg State.vregs proj).symm,
    (congrArg State.fpsr proj).symm,(congrArg State.tpidrEl0 proj).symm⟩,
    fun p hp => (cells p hp).symm⟩

variable (a : Coupled (ownership b stk fixed) s u)
include a

theorem stable (ready : b.Ready q) : b.Stable q s.mem u.mem := by
  have scratch (r : Region) (sub : ∀ p, r.Contains p → b.scratch.Contains p) :
      Same s.mem u.mem r :=
    fun p hit => a.cell _ (.inr (.inr (.inl (sub p hit))))
  exact ⟨fun r hr p hit => a.cell p (.inl (.inl ⟨r,hr,hit⟩)),
    scratch _ (ready.inside _ (by simp)).2,scratch _ (ready.inside _ (by simp)).2,
    fun p hp => a.cell _ (.inr (.inr (.inr hp)))⟩

theorem working (h : Working s b q k) :
    Working u b q k ∧ ∀ p, cursor u p = cursor s p := by
  obtain ⟨raw,built,_⟩ := (a.stable h.ready).transport h.ready h.payload
  refine ⟨⟨h.ready,raw,built k h.table,
    (a.regs _).trans h.commitments,
    (a.regs _).trans h.commitmentIndices,
    (a.regs _).trans h.cellIndices,
    (a.regs _).trans h.cells,
    (a.regs _).trans h.proofs,
    (a.regs _).trans h.dest,
    (a.regs _).trans h.result,
    (a.regs _).trans h.m,
    (a.regs _).trans h.n⟩,?_⟩
  intro p
  exact a.regs _

#print axioms working
end Coupled
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
