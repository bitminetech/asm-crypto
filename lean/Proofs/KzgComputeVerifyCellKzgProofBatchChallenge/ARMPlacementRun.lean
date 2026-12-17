import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMPlacementSafety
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

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Iteration (Record record)
variable {image : Crypto.Kzg.CellChallenge.ARM64.Image} {f g : Record} {fp : BitVec 32}

structure ToLoop (r : Runtime base b q fixed) (tick : Nat) (x : Point)
    (f : Record) (z : Point) : Prop where
  path : Prefix r tick x f z
  entered : Entered r z
  ready : b.Ready q
  bound : f.length ≤ 160

namespace ToLoop

theorem go (h : Screened r tick x f y none) :
    ∃ z, ToLoop r tick x (f ++ record (Block.request.trace y.cpu)) z := by
  obtain ⟨pos,ready,inputs⟩ := h.goal
  have act := h.frame.active
  have checked := Placement.checked act.context ready inputs pos
  obtain ⟨placed,head⟩ := inputs.start ready (Placement.permissions ready act.context.rights)
  obtain ⟨z,path,live,same⟩ := act.execute (tick + f.length) checked placed.stack
  have loc : Located base .commitBound z.cpu := by
    have atHead := placed.pc
    unfold Located at pos
    rw [pos,BitVec.add_assoc] at atHead
    exact same.pc.trans atHead
  have inside := (ready.inside b.request (by simp)).2
  have stack : b.request.Disjoint (spill r.start) :=
    fun p hit => r.entry.regions.stackStorage p ⟨r.entry.spill_inside p hit.2,inside p hit.1⟩
  have dest : b.request.Disjoint b.output :=
    fun p hit => ready.separate p ⟨inside p hit.1,hit.2⟩

  have held : HeldFrame r.start b y.cpu (installed y.cpu) := by
    refine ⟨?_,?_,Placement.preserved inputs (Placement.permissions ready act.context.rights)⟩
    · rw [placed.memory]; exact ready.install_kept _ stack
    · rw [placed.memory]; exact ready.install_kept _ dest

  have total := held.trans (same.held r.entry)
  refine ⟨z,h.path.next path,⟨⟨live,same.head head,loc⟩,
    h.frame.saved.trans total.spills,h.frame.output.trans total.output,
    h.frame.fixedCPU.trans total.platform⟩,ready,?_⟩
  rw [List.length_append,Iteration.record_length]
  exact Nat.add_le_add h.bound (Block.trace_bound _ _)

theorem pair {ta tb : Nat} (level : r.top = d.top)
    (a : Screened r ta x f z none) (c : Screened d tb y f t none) :
    ∃ g u v, ToLoop r ta x g u ∧ ToLoop d tb y g v := by
  obtain ⟨u,p⟩ := go a
  obtain ⟨v,w⟩ := go c
  obtain ⟨l,ready,inputs⟩ := a.goal
  obtain ⟨h,_,args⟩ := c.goal
  have eq := Placement.trace_same inputs args (l.trans h.symm)
    (a.frame.active.level.trans (level.trans c.frame.active.level.symm))
    (Placement.permissions ready a.frame.active.context.rights)
    (Placement.permissions ready c.frame.active.context.rights)
  rw [← eq] at w
  exact ⟨_,u,v,p,w⟩

#print axioms go
#print axioms pair
end ToLoop
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
