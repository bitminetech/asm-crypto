import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexReplay
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVNestedReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.RISCV64 (BorrowAgreement)

/-- The scheduled result agrees with the serial result on the modelled
processor and on all bytes protected from environmental writes. -/
structure Coupled (sc : BorrowScope) (s u : CPU) : Prop where
  pc : u.pc = s.pc
  regs : ∀ r, u.reg r = s.reg r
  cell : ∀ p, sc.protected p → u.mem.cells p = s.mem.cells p

namespace Coupled
variable {s u : CPU} {sc : BorrowScope} {b : Buffers} {q : Request}
  {fixed : Region → Prop} {stk : Region} {k : Nat}

theorem of_agreement (a : BorrowAgreement sc.protected s u) : Coupled sc s u :=
  ⟨a.pc.symm,fun r => by unfold CPU.reg;rw [a.registers],fun p hp => (a.memory p hp).symm⟩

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
  cases p <;> exact a.regs _

#print axioms working
end Coupled
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
