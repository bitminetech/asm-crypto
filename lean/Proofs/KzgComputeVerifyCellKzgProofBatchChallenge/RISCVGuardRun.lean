import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVGuardSafety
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

def Runtime.beginAt (r : Runtime base b q fixed) (m : Machine) : Point := ⟨r.start,m⟩

structure Beginning (r : Runtime base b q fixed) (x : Point) : Prop where
  cpu : x.cpu = r.start
  pc : r.start.pc = base
  board : ScalarBoard x.machine
  agrees : StateAgrees x.machine r.start

structure FramedPoint (r : Runtime base b q fixed) (x : Point) : Prop where
  active : Active r x
  saved : Same (saved r.start).mem x.cpu.mem (spill r.start)
  output : Same r.start.mem x.cpu.mem b.output
  scratch : Same r.start.mem x.cpu.mem b.scratch
  fixedCPU : x.cpu.reg 3#5 = r.start.reg 3#5 ∧ x.cpu.reg 4#5 = r.start.reg 4#5

theorem FramedPoint.move (a : FramedPoint r x) (live : Active r y)
    (h : HeldFrame r.start b x.cpu y.cpu)
    (space : Same x.cpu.mem y.cpu.mem b.scratch) : FramedPoint r y :=
  ⟨live,a.saved.trans h.spills,a.output.trans h.output,a.scratch.trans space,
    ⟨h.platform.1.trans a.fixedCPU.1,h.platform.2.trans a.fixedCPU.2⟩⟩

namespace Beginning
variable (a : Beginning r x)
include a

theorem guard (tick : Nat) :
    ∃ y, Segment r tick x (Block.entry.trace r.start) y ∧ FramedPoint r y ∧
      Coupled (ownership b (stack r.start) fixed) (afterGuard r.start) y.cpu := by
  have pos : Located base .entry r.start := by
    change r.start.pc = base + 0#64
    simp [a.pc]
  obtain ⟨cap,k,_⟩ := entry_decision r.entry.arguments r.entry.regions.toValid
  have pre := r.entry.opened cap k
  let ctx : IndexMark.Context base b (stack r.start) fixed r.start := {
    env := r.env
    code := r.image.wrapper _ (fun _ _ _ _ => rfl)
    held := r.image.held r.entry.regions
    machine := x.machine
    board := a.board
    initial := a.agrees
    place := r.image.place _ (fun _ _ _ _ => rfl)
    exec := r.image.exec _ (fun _ _ _ _ => rfl)
    rights := r.initial
    ram := r.ram }

  obtain ⟨u,actual⟩ := (GuardTrace.verified ctx r.entry pos).execute tick
  have carry := ctx.carried r.entry.regions actual.path actual.allowed
  have same := actual.same

  obtain ⟨last,run,agrees,system⟩ := actual.path
  let y : Point := ⟨u,last⟩
  have path : Segment r tick x (Block.entry.trace r.start) y := by
    unfold Segment;rw [a.cpu];exact ⟨run,actual.allowed,system,agrees⟩
  have ok : Active r y := ⟨⟨carry,a.board.of_system system,agrees⟩,(same.regs _).trans pre.stack⟩
  have plat := And.intro ((same.regs _).trans pre.gp) ((same.regs _).trans pre.tp)

  have hold := same.held r.entry
  exact ⟨y,path,⟨ok,pre.spillKept.trans hold.spills,
    (pre.outside _ r.entry.regions.stackOutput).trans hold.output,
    (pre.outside _ r.entry.regions.stackStorage).trans
      (fun p hit => same.cell p (.inr (.inr (.inl hit)))),plat⟩,same⟩

#print axioms guard
end Beginning
#print axioms FramedPoint.move
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
