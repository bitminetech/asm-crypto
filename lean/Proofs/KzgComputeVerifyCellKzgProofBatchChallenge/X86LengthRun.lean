import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LengthSafety
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrInverse.X86_64 (return_public return_grants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64 (savedReg)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}
open Crypto.Poly1305.X86_64 (localAccesses)

namespace Counts

theorem moveBlockInputs (ok : Active r y)
    (same : Coupled (ownership b (stack r.start) fixed) s y.cpu) (a : BlockInputs s b q) :
    BlockInputs y.cpu b q := by
  have shared : b.InputsKept (byteView s.mem) (byteView y.cpu.mem) :=
    fun region hit p inside => same.cell _ (.inl (.inl ⟨_,hit,inside⟩))
  have headers := a.headers.transport r.entry.regions.toValid shared
    (fun _ hit => same.cell _ (.inr (.inr (.inl hit))))
  have data := a.payload.transport r.entry.regions.toValid shared

  have kept : Same (byteView s.mem) (byteView y.cpu.mem) (locals y.cpu) :=
    fun p hit => same.cell _ (.inr (.inl (ok.inside p hit)))
  have m := a.m
  have n := a.n
  rw [byteView_read64,← same.regs .rsp] at m n
  refine ⟨headers,data,same.live.trans a.live,
    (same.regs _).trans a.commitments,
    (same.regs _).trans a.commitmentIndices,
    (same.regs _).trans a.cellIndices,
    (same.regs _).trans a.cells,
    (same.regs _).trans a.proofs,
    (same.regs _).trans a.dest,?_,?_⟩
  · rw [byteView_read64]
    exact (kept.first (frame ok).valid (by change 8 ≤ 24;decide)).trans m
  · rw [byteView_read64]
    exact (kept.word (frame ok).valid 8 (by change 16 ≤ 24;decide)).trans n

theorem moveLengthInputs (ok : Active r y)
    (same : Coupled (ownership b (stack r.start) fixed) s y.cpu) (a : LengthInputs s b q) :
    LengthInputs y.cpu b q := by
  have shared : b.InputsKept (byteView s.mem) (byteView y.cpu.mem) :=
    fun region hit p inside => same.cell _ (.inl (.inl ⟨_,hit,inside⟩))
  have headers := a.headers.transport r.entry.regions.toValid shared
    (fun _ hit => same.cell _ (.inr (.inr (.inl hit))))
  have data := a.payload.transport r.entry.regions.toValid shared

  have kept : Same (byteView s.mem) (byteView y.cpu.mem) (locals y.cpu) :=
    fun p hit => same.cell _ (.inr (.inl (ok.inside p hit)))
  have m := a.m
  have n := a.n
  rw [byteView_read64,← same.regs .rsp] at m n
  refine ⟨headers,data,same.live.trans a.live,
    (same.regs _).trans a.commitments,
    (same.regs _).trans a.commitmentIndices,
    (same.regs _).trans a.cellIndices,
    (same.regs _).trans a.cells,
    (same.regs _).trans a.proofs,
    (same.regs _).trans a.dest,?_,?_,(same.regs _).trans a.count⟩
  · rw [byteView_read64]
    exact (kept.first (frame ok).valid (by change 8 ≤ 24;decide)).trans m
  · rw [byteView_read64]
    exact (kept.word (frame ok).valid 8 (by change 16 ≤ 24;decide)).trans n

theorem opened (a : Beginning r x) (tick : Nat) :
    ∃ y, Segment r tick x (Block.entry.trace r.start) y ∧ FramedPoint r y ∧
      BlockInputs y.cpu b q ∧
      y.cpu.rip = base + if b.scratch.bytes < required q then 505#64 else 74#64 := by
  obtain ⟨y,path,framed,same⟩ := a.guard tick
  obtain ⟨_,_,inputs,loc⟩ := entry_decision r.entry.arguments r.entry.regions.toValid r.entry.live (by rw [a.pc];exact r.image.branches (.leave .shortSpace))
  rw [a.pc] at loc
  exact ⟨y,path,framed,moveBlockInputs framed.active same inputs,same.pc.trans loc⟩

#print axioms opened

theorem runA (f : FramedPoint r x) (a : BlockInputs x.cpu b q)
    (pos : Located base .lengthA x.cpu) (tick : Nat) :
    ∃ y, Segment r tick x (Block.lengthA.trace x.cpu) y ∧ FramedPoint r y ∧
      LengthInputs y.cpu b q ∧ y.cpu.rip = base +
        if q.cellIndices.size = q.n then 94#64 else 525#64 := by
  obtain ⟨inputs,keep,loc⟩ := effectA a r.entry.regions.toValid pos r.image.branches
  have checked := checkedA f.active.context r.entry.regions.toValid a pos r.image.branches (frame f.active)
  obtain ⟨y,path,ok,same⟩ := f.active.execute tick checked keep.stack keep.live
  have held := (keep.held r.start b (same.platform.symm.trans path.platform)).trans (same.held r.entry)
  have space : Same (byteView x.cpu.mem) (byteView y.cpu.mem) b.scratch := by
    intro p hit
    rw [same.cell p (.inr (.inr (.inl hit))),keep.memory]
  exact ⟨y,path,f.move ok held space,moveLengthInputs ok same inputs,same.pc.trans loc⟩

#print axioms runA

theorem runB (f : FramedPoint r x) (a : LengthInputs x.cpu b q)
    (pos : Located base .lengthB x.cpu) (tick : Nat) :
    ∃ y, Segment r tick x (Block.lengthB.trace x.cpu) y ∧ FramedPoint r y ∧
      LengthInputs y.cpu b q ∧ y.cpu.rip = base +
        if q.cells.size = q.n then 104#64 else 525#64 := by
  obtain ⟨inputs,keep,loc⟩ := effectB a r.entry.regions.toValid pos r.image.branches
  have checked := checkedB f.active.context r.entry.regions.toValid a pos r.image.branches
  obtain ⟨y,path,ok,same⟩ := f.active.execute tick checked keep.stack keep.live
  have held := (keep.held r.start b (same.platform.symm.trans path.platform)).trans (same.held r.entry)
  have space : Same (byteView x.cpu.mem) (byteView y.cpu.mem) b.scratch := by
    intro p hit
    rw [same.cell p (.inr (.inr (.inl hit))),keep.memory]
  exact ⟨y,path,f.move ok held space,moveLengthInputs ok same inputs,same.pc.trans loc⟩

#print axioms runB

theorem runC (f : FramedPoint r x) (a : LengthInputs x.cpu b q)
    (pos : Located base .lengthC x.cpu) (tick : Nat) :
    ∃ y, Segment r tick x (Block.lengthC.trace x.cpu) y ∧ FramedPoint r y ∧
      LengthInputs y.cpu b q ∧ y.cpu.rip = base +
        if q.proofs.size = q.n then 114#64 else 525#64 := by
  obtain ⟨inputs,keep,loc⟩ := effectC a r.entry.regions.toValid pos r.image.branches
  have checked := checkedC f.active.context r.entry.regions.toValid a pos r.image.branches
  obtain ⟨y,path,ok,same⟩ := f.active.execute tick checked keep.stack keep.live
  have held := (keep.held r.start b (same.platform.symm.trans path.platform)).trans (same.held r.entry)
  have space : Same (byteView x.cpu.mem) (byteView y.cpu.mem) b.scratch := by
    intro p hit
    rw [same.cell p (.inr (.inr (.inl hit))),keep.memory]
  exact ⟨y,path,f.move ok held space,moveLengthInputs ok same inputs,same.pc.trans loc⟩

#print axioms runC
end Counts
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
