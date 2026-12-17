import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexReplay
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86NestedReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Baseline (KeepsBorrowed)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)
open Crypto.X86_64 (platformState)

/-- The scheduled result agrees with the serial result on the modelled
processor and on all bytes protected from environmental writes. -/
structure Coupled (sc : BorrowScope) (s u : Cpu) : Prop where
  pc : u.rip = s.rip
  regs : ∀ r, u.regs.get r = s.regs.get r
  live : u.ms = s.ms
  platform : platformState u = platformState s
  direction : u.flags.df = s.flags.df
  cell : ∀ p, sc.protected p → (byteView u.mem).cells p = (byteView s.mem).cells p

namespace Coupled
variable {s u : Cpu} {sc : BorrowScope} {b : Buffers} {q : Request}
  {fixed : Region → Prop} {stk : Region} {k : Nat}

theorem of_kept (s : Cpu) (m : Mem) (kept : KeepsBorrowed sc s.mem.read m.read) :
    Coupled sc s {s with mem := m} :=
  ⟨rfl,fun _ => rfl,rfl,rfl,rfl,fun p hp => same_cell_of_read (kept p hp)⟩

variable (a : Coupled (ownership b stk fixed) s u)
include a

theorem stable (ready : b.Ready q) : b.Stable q (byteView s.mem) (byteView u.mem) := by
  have scratch (r : Region) (sub : ∀ p, r.Contains p → b.scratch.Contains p) :
      Same (byteView s.mem) (byteView u.mem) r :=
    fun p hit => a.cell _ (.inr (.inr (.inl (sub p hit))))
  exact ⟨fun r hr p hit => a.cell p (.inl (.inl ⟨r,hr,hit⟩)),
    scratch _ (ready.inside _ (by simp)).2,scratch _ (ready.inside _ (by simp)).2,
    fun p hp => a.cell _ (.inr (.inr (.inr hp)))⟩

theorem working (h : Working s b q k) (sub : ∀ p, (locals s).Contains p → stk.Contains p) :
    Working u b q k ∧ ∀ p, cursor u p = cursor s p := by
  obtain ⟨raw,built,_⟩ := (a.stable h.ready).transport h.ready h.payload
  obtain ⟨frame,m,n,index⟩ := h.keep_locals (a.regs .rsp)
    (fun p hit => a.cell p (.inr (.inl (sub p hit))))
  refine ⟨⟨h.ready,raw,built k h.table,
    (a.regs _).trans h.commitments,
    (a.regs _).trans h.commitmentIndices,
    (a.regs _).trans h.cellIndices,
    (a.regs _).trans h.cells,
    (a.regs _).trans h.proofs,
    (a.regs _).trans h.dest,m,n,a.live.trans h.live,frame⟩,?_⟩
  intro p
  cases p
  · exact index
  · exact a.regs .rax
  · exact index
  · exact index

#print axioms working
end Coupled
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
