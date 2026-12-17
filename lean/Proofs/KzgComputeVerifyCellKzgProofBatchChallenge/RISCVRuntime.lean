import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLoopImage
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVItemEnd
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVItemStart
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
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

structure Runtime (base : Address) (b : Buffers) (q : Request) (fixed : Region → Prop) where
  start : CPU
  entry : EntryData start b q fixed
  initial : AccessRights b (stack start) fixed start
  image : LoopImage base fixed start
  env : Crypto.RISCV64.MemorySchedule (ownership b (stack start) fixed).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ i v, EnvironmentAccess (ownership b (stack start) fixed) (event i v)
  ram : ∀ p, (ownership b (stack start) fixed).protected p → RAMWindow p 1

structure Point where
  cpu : CPU
  machine : Machine

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

def Runtime.top (r : Runtime base b q fixed) := r.start.reg 2#5 - 112#64

structure Available (r : Runtime base b q fixed) (x : Point) : Prop where
  carried : Carried b (stack r.start) fixed r.start x.cpu
  board : ScalarBoard x.machine
  agrees : StateAgrees x.machine x.cpu

structure Active (r : Runtime base b q fixed) (x : Point) : Prop extends Available r x where
  level : x.cpu.reg 2#5 = r.top

variable {x y z : Point}

def Available.parser (a : Available r x) : ParseEntry.Context b (stack r.start) fixed x.cpu where
  event := r.event
  permitted := r.permitted
  machine := x.machine
  board := a.board
  initial := a.agrees
  ram := r.ram
theorem Available.rights (a : Available r x) (initial : AccessRights b (stack r.start) fixed r.start) :
    AccessRights b (stack r.start) fixed x.cpu := a.carried.rights initial

def Active.context (a : Active r x) : IndexMark.Context base b (stack r.start) fixed x.cpu where
  env := r.env
  code := r.image.wrapper _ a.carried.image
  held := r.image.held r.entry.regions
  machine := x.machine
  board := a.board
  initial := a.agrees
  place := r.image.place _ a.carried.image
  exec := r.image.exec _ a.carried.image
  rights := a.rights r.initial
  ram := r.ram

def Segment (r : Runtime base b q fixed) (tick : Nat) (x : Point) (es : Trace) (y : Point) : Prop :=
  SailWrapper r.env tick x.machine x.cpu es y.machine y.cpu ∧
  Allowed (ownership b (stack r.start) fixed) es ∧
  SystemRegistersAgree x.machine y.machine ∧ StateAgrees y.machine y.cpu

theorem Active.step (a : Active r x)
    (path : a.context.Segment tick es u) (allowed : Allowed (ownership b (stack r.start) fixed) es)
    : ∃ y, y.cpu = u ∧ Segment r tick x es y ∧ Available r y := by
  have kept := a.carried.trans (a.context.carried r.entry.regions path allowed)
  obtain ⟨last,run,agrees,system⟩ := path
  exact ⟨⟨u,last⟩,rfl,⟨run,allowed,system,agrees⟩,kept,a.board.of_system system,agrees⟩

theorem Active.move (a : Active r x) (actual : a.context.Executed tick es v u)
    (level : u.reg 2#5 = x.cpu.reg 2#5) :
    ∃ y, y.cpu = u ∧ Segment r tick x es y ∧ Active r y := by
  obtain ⟨y,eq,path,available⟩ := a.step actual.path actual.allowed
  exact ⟨y,eq,path,available,by rw [eq,level,a.level]⟩

#print axioms Active.step
#print axioms Active.move
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
