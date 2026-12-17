import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexArgs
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

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}
open Crypto.KzgCellIndices.ARM64 (instructions image)

structure IndexImage (r : Runtime base b q fixed) : Prop where
  listed : fixed ⟨CallSite.indices.target base,44⟩
  rom : ∀ u, Unaltered fixed r.start u →
    (image (CallSite.indices.target base)).CodeLoaded u.mem

namespace IndexImage

theorem admit_call (m : IndexImage r) (a : Available r x)
    (pending : IndexArgs base b q v) (l : Launch r.start v x.cpu .indices base) :
    IndexEntry b q (stack r.start) fixed (CallSite.indices.target base) x.cpu := by
  refine l.indices r.entry pending.work pending.input pending.count m.listed
    (l.status.symm.trans a.live) (m.rom _ a.carried.image) (a.rights r.initial)

def resources (r : Runtime base b q fixed) :
    IndexEntry.Resources b (stack r.start) fixed where
  env := r.env

end IndexImage
open IndexImage

structure IndexRun (r : Runtime base b q fixed) (tick : Nat) (x : Point) (es : Trace)
    (y : Point) : Prop where
  image : IndexImage r
  incoming : Available r x
  entry : IndexEntry b q (stack r.start) fixed (CallSite.indices.target base) x.cpu
  actual : IndexEntry.Checked entry r.entry.regions (resources r) tick es y.cpu

namespace IndexRun

theorem execute_checked (m : IndexImage r) (a : Available r x)
    (p : IndexArgs base b q v) (l : Launch r.start v x.cpu .indices base) (tick : Nat) :
    ∃ y, IndexRun r tick x (IndexEntry.publicTrace b q (CallSite.indices.target base) x.cpu) y := by
  have h := m.admit_call a p l
  obtain ⟨u,actual⟩ := IndexEntry.execute_checked h r.entry.regions (resources r) tick
  exact ⟨⟨u⟩,m,a,h,actual⟩

variable (h : IndexRun r tick x es y)
include h

theorem carried : Carried b (stack r.start) fixed x.cpu y.cpu := by
  refine ⟨fun p hit => h.actual.keeps p (.inl hit),fun rights => ⟨?_,?_⟩⟩
  · intro p hit
    refine (Crypto.ARM64.Imported.canRead_cells_eq _ _ p 1 ?_).trans (rights.read p hit)
    intro i hi
    have z : i = 0 := by omega
    simpa [z] using h.actual.keeps p hit
  · intro p hit
    refine (Crypto.ARM64.Imported.canWrite_cells_eq _ _ p 1 ?_).trans (rights.write p hit)
    intro i hi
    have z : i = 0 := by omega
    simpa [z] using h.actual.keeps p (.inr hit)

theorem held : HeldFrame r.start b x.cpu y.cpu := by
  refine ⟨fun p hit => h.actual.keeps p (.inr (.inl (r.entry.spill_inside p hit))),
    fun p hit => h.actual.keeps p (.inr (.inr (.inr hit))),?_⟩
  have result := h.actual.result
  exact ⟨result.registers.regs 18#5 (by decide),result.registers.vectors,
    result.registers.fpsr,result.registers.threadPointer⟩

theorem arrive (p : IndexArgs base b q v) (l : Launch r.start v x.cpu .indices base) :
    Active r y ∧ Working y.cpu b q q.m ∧ y.cpu.pc = CallSite.indices.link base ∧
      statusWord y.cpu = BitVec.ofNat 64 (check (indexBytes q.cellIndices)).number := by
  obtain ⟨pc,word,abi,same⟩ := l.indices_return r.entry h.entry h.actual
  have available : Available r y :=
    ⟨h.incoming.carried.trans h.carried,abi.live⟩
  exact ⟨⟨available,abi.stack.trans (l.sp.symm.trans l.frame.level)⟩,
    (p.work.resume abi same).1,pc,word⟩

#print axioms execute_checked
#print axioms held
#print axioms arrive
end IndexRun
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
