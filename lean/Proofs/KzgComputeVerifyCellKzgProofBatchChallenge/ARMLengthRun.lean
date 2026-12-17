import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLengthSafety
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

theorem moveBlockInputs (_ok : Active r y)
    (same : Coupled (ownership b (stack r.start) fixed) s y.cpu) (a : BlockInputs s b q) :
    BlockInputs y.cpu b q := by
  have shared : b.InputsKept s.mem y.cpu.mem :=
    fun region hit p inside => same.cell _ (.inl (.inl ⟨_,hit,inside⟩))
  have headers := a.headers.transport r.entry.regions.toValid shared
    (fun _ hit => same.cell _ (.inr (.inr (.inl hit))))
  have data := a.payload.transport r.entry.regions.toValid shared
  refine ⟨headers,data,
    (same.regs _).trans a.commitments,
    (same.regs _).trans a.commitmentIndices,
    (same.regs _).trans a.cellIndices,
    (same.regs _).trans a.cells,
    (same.regs _).trans a.proofs,
    (same.regs _).trans a.dest,
    (same.regs _).trans a.result,
    (same.regs _).trans a.m,
    (same.regs _).trans a.n⟩

theorem moveLengthInputs (_ok : Active r y)
    (same : Coupled (ownership b (stack r.start) fixed) s y.cpu) (a : LengthInputs s b q) :
    LengthInputs y.cpu b q := by
  have shared : b.InputsKept s.mem y.cpu.mem :=
    fun region hit p inside => same.cell _ (.inl (.inl ⟨_,hit,inside⟩))
  have headers := a.headers.transport r.entry.regions.toValid shared
    (fun _ hit => same.cell _ (.inr (.inr (.inl hit))))
  have data := a.payload.transport r.entry.regions.toValid shared
  refine ⟨headers,data,
    (same.regs _).trans a.commitments,
    (same.regs _).trans a.commitmentIndices,
    (same.regs _).trans a.cellIndices,
    (same.regs _).trans a.cells,
    (same.regs _).trans a.proofs,
    (same.regs _).trans a.dest,
    (same.regs _).trans a.result,
    (same.regs _).trans a.m,
    (same.regs _).trans a.n⟩

theorem opened (a : Beginning r x) (tick : Nat) :
    ∃ y, Segment r tick x (Block.entry.trace r.start) y ∧ FramedPoint r y ∧
      BlockInputs y.cpu b q ∧
      y.cpu.pc = base + if b.scratch.bytes < required q then 464#64 else 88#64 := by
  obtain ⟨y,path,framed,same⟩ := a.guard tick
  obtain ⟨_,_,inputs,loc⟩ := entry_decision r.entry.arguments r.entry.regions.toValid r.entry.save
  rw [a.pc] at loc
  exact ⟨y,path,framed,moveBlockInputs framed.active same inputs,same.pc.trans loc⟩

#print axioms opened

theorem runA (f : FramedPoint r x) (a : BlockInputs x.cpu b q)
    (pos : Located base .lengthA x.cpu) (tick : Nat) :
    ∃ y, Segment r tick x (Block.lengthA.trace x.cpu) y ∧ FramedPoint r y ∧
      LengthInputs y.cpu b q ∧ y.cpu.pc = base +
        if q.cellIndices.size = q.n then 104#64 else 496#64 := by
  obtain ⟨inputs,keep,loc⟩ := effectA a r.entry.regions.toValid pos f.active.context.rights
  have checked := checkedA f.active.context r.entry.regions.toValid a pos
  obtain ⟨y,path,ok,same⟩ := f.active.execute tick checked keep.stack
  have held := (keep.held r.start b).trans (same.held r.entry)
  have space : Same x.cpu.mem y.cpu.mem b.scratch := by
    intro p hit
    rw [same.cell p (.inr (.inr (.inl hit))),keep.memory]
  exact ⟨y,path,f.move ok held space,moveLengthInputs ok same inputs,same.pc.trans loc⟩

#print axioms runA

theorem runB (f : FramedPoint r x) (a : LengthInputs x.cpu b q)
    (pos : Located base .lengthB x.cpu) (tick : Nat) :
    ∃ y, Segment r tick x (Block.lengthB.trace x.cpu) y ∧ FramedPoint r y ∧
      LengthInputs y.cpu b q ∧ y.cpu.pc = base +
        if q.cells.size = q.n then 116#64 else 496#64 := by
  obtain ⟨inputs,keep,loc⟩ := effectB a r.entry.regions.toValid pos f.active.context.rights
  have checked := checkedB f.active.context r.entry.regions.toValid a pos
  obtain ⟨y,path,ok,same⟩ := f.active.execute tick checked keep.stack
  have held := (keep.held r.start b).trans (same.held r.entry)
  have space : Same x.cpu.mem y.cpu.mem b.scratch := by
    intro p hit
    rw [same.cell p (.inr (.inr (.inl hit))),keep.memory]
  exact ⟨y,path,f.move ok held space,moveLengthInputs ok same inputs,same.pc.trans loc⟩

#print axioms runB

theorem runC (f : FramedPoint r x) (a : LengthInputs x.cpu b q)
    (pos : Located base .lengthC x.cpu) (tick : Nat) :
    ∃ y, Segment r tick x (Block.lengthC.trace x.cpu) y ∧ FramedPoint r y ∧
      LengthInputs y.cpu b q ∧ y.cpu.pc = base +
        if q.proofs.size = q.n then 128#64 else 496#64 := by
  obtain ⟨inputs,keep,loc⟩ := effectC a r.entry.regions.toValid pos f.active.context.rights
  have checked := checkedC f.active.context r.entry.regions.toValid a pos
  obtain ⟨y,path,ok,same⟩ := f.active.execute tick checked keep.stack
  have held := (keep.held r.start b).trans (same.held r.entry)
  have space : Same x.cpu.mem y.cpu.mem b.scratch := by
    intro p hit
    rw [same.cell p (.inr (.inr (.inl hit))),keep.memory]
  exact ⟨y,path,f.move ok held space,moveLengthInputs ok same inputs,same.pc.trans loc⟩

#print axioms runC
end Counts
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
