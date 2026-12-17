import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMGuardSafety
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

def Runtime.beginAt (r : Runtime base b q fixed) : Point := ⟨r.start⟩

structure Beginning (r : Runtime base b q fixed) (x : Point) : Prop where
  cpu : x.cpu = r.start
  pc : r.start.pc = base
  live : r.start.status = .Running

structure FramedPoint (r : Runtime base b q fixed) (x : Point) : Prop where
  active : Active r x
  saved : Same (saved r.start).mem x.cpu.mem (spill r.start)
  output : Same r.start.mem x.cpu.mem b.output
  scratch : Same r.start.mem x.cpu.mem b.scratch
  fixedCPU : FixedCPU r.start x.cpu

theorem FramedPoint.move (a : FramedPoint r x) (live : Active r y)
    (h : HeldFrame r.start b x.cpu y.cpu)
    (space : Same x.cpu.mem y.cpu.mem b.scratch) : FramedPoint r y :=
  ⟨live,a.saved.trans h.spills,a.output.trans h.output,a.scratch.trans space,
    a.fixedCPU.trans h.platform⟩

namespace Beginning
variable (a : Beginning r x)
include a

theorem guard (tick : Nat) :
    ∃ y, Segment r tick x (Block.entry.trace r.start) y ∧ FramedPoint r y ∧
      Coupled (ownership b (stack r.start) fixed) (afterGuard r.start) y.cpu := by
  have pos : Located base .entry r.start := by
    change r.start.pc = base + 0#64
    simp [a.pc]
  obtain ⟨cap,k,_⟩ := entry_decision r.entry.arguments r.entry.regions.toValid r.entry.save
  have pre := r.entry.opened cap k
  let ctx : IndexMark.Context base b (stack r.start) fixed r.start := {
    env := r.env
    code := r.image.wrapper _ (fun _ _ _ _ => rfl)
    held := r.image.held r.entry.regions
    live := a.live
    rights := r.initial }

  obtain ⟨u,actual⟩ := (GuardTrace.verified ctx r.entry pos).execute tick
  have carry := ctx.carried r.entry.regions actual.path actual.allowed
  have same := actual.same

  let y : Point := ⟨u⟩
  have path : Segment r tick x (Block.entry.trace r.start) y := by
    unfold Segment;rw [a.cpu];exact ⟨actual.path,actual.allowed⟩
  have ok : Active r y := ⟨⟨carry,same.status.trans (pre.status.trans a.live)⟩,
    same.stack.trans pre.stack⟩
  have plat := pre.fixed.trans same.fixed

  have hold := same.held r.entry
  exact ⟨y,path,⟨ok,pre.spillKept.trans hold.spills,
    (pre.outside _ r.entry.regions.stackOutput).trans hold.output,
    (pre.outside _ r.entry.regions.stackStorage).trans
      (fun p hit => same.cell p (.inr (.inr (.inl hit)))),plat⟩,same⟩

#print axioms guard
end Beginning
#print axioms FramedPoint.move
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
