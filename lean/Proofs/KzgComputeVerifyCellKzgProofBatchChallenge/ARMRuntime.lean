import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMLoopImage
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMItemEnd
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMItemStart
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

structure Runtime (base : Address) (b : Buffers) (q : Request) (fixed : Region → Prop) where
  start : State
  entry : EntryData start b q fixed
  initial : AccessRights b (stack start) fixed start
  image : LoopImage base fixed start
  env : BorrowEnvironment (ownership b (stack start) fixed) (fun _ => True)

structure Point where
  cpu : State

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

def Runtime.top (r : Runtime base b q fixed) := r.start.sp - 96#64

structure Available (r : Runtime base b q fixed) (x : Point) : Prop where
  carried : Carried b (stack r.start) fixed r.start x.cpu
  live : x.cpu.status = .Running

structure Active (r : Runtime base b q fixed) (x : Point) : Prop extends Available r x where
  level : x.cpu.sp = r.top

variable {x y z : Point}

theorem Available.rights (a : Available r x) (initial : AccessRights b (stack r.start) fixed r.start) :
    AccessRights b (stack r.start) fixed x.cpu := a.carried.rights initial

def Active.context (a : Active r x) : IndexMark.Context base b (stack r.start) fixed x.cpu where
  env := r.env
  code := r.image.wrapper _ a.carried.image
  held := r.image.held r.entry.regions
  live := a.live
  rights := a.rights r.initial

def Segment (r : Runtime base b q fixed) (tick : Nat) (x : Point) (es : Trace) (y : Point) : Prop :=
  LinkedSchedule (imageAt base) r.env tick x.cpu es y.cpu ∧
  Allowed (ownership b (stack r.start) fixed) es

theorem Active.step (a : Active r x)
    (path : a.context.Segment tick es u) (allowed : Allowed (ownership b (stack r.start) fixed) es)
    (live : u.status = .Running)
    : ∃ y, y.cpu = u ∧ Segment r tick x es y ∧ Available r y := by
  have kept := a.carried.trans (a.context.carried r.entry.regions path allowed)
  exact ⟨⟨u⟩,rfl,⟨path,allowed⟩,kept,live⟩

theorem Active.move (a : Active r x) (actual : a.context.Executed tick es v u)
    (level : u.sp = x.cpu.sp)
    (live : u.status = .Running) :
    ∃ y, y.cpu = u ∧ Segment r tick x es y ∧ Active r y := by
  obtain ⟨y,eq,path,available⟩ := a.step actual.path actual.allowed live
  exact ⟨y,eq,path,available,by rw [eq,level,a.level]⟩

#print axioms Active.step
#print axioms Active.move
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
