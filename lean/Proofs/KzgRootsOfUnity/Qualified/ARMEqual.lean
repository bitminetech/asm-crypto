import Proofs.KzgRootsOfUnity.Qualified.ARMPaired
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (BorrowEnvironment InstructionObservation observedAccessEvent)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)

structure Call (base : Word) where
  cpu : State
  order : Nat
  invocation : Invocation base cpu order

structure Environment {base : Word} (c : Call base) where
  memory : BorrowEnvironment (scope base c.cpu c.order) (fun _ => True)
  fpcr : BitVec 32

structure Result {base : Word} (c : Call base) (out : State) : Prop where
  pc : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  running : out.status = .Running
  status : out.readReg64 .x0 = 0
  saves : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  platform : RegisterFrame platformRegister c.cpu out
  table : TableContract out.mem (c.cpu.readReg64 .x1) c.order
  frame : ∀ p, (scope base c.cpu c.order).shared p → out.mem.cells p = c.cpu.mem.cells p

def samePublic {base : Word} (a b : Call base) : Prop :=
  a.order = b.order ∧ a.cpu.sp = b.cpu.sp ∧ a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0 ∧
    a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1 ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

def scheduled {base : Word} (c : Call base) (env : Environment c)
    (events : List InstructionObservation) (out : State) : Prop :=
  FramedSchedule (imageAt base) env.memory modelStep (modelEnvironment env.memory) 0
    ⟨c.cpu, env.fpcr⟩ events ⟨out, env.fpcr⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu c.order
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick state := env.memory.accesses tick state trivial
  result := Result
  stepBound := fun c => stepBound c.order
  scheduled := scheduled
  costed := fun c env profile events out cost => scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := samePublic

namespace kzg_roots_of_unity

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, ran, bound, pc, stack, live, status, saves, platform, table, frame, owned⟩ :=
      reference_with_fpcr c.invocation env.memory env.fpcr
    exact ⟨out, events, ran, bound, ⟨pc, stack, live, status, saves, platform, prefix_contract table, frame⟩,
      fun e hit access member => (List.mem_singleton.mp member).symm ▸ owned e hit⟩
  · intro base a b left right publicCall profile
    rcases a with ⟨s, orderA, a⟩
    rcases b with ⟨t, orderB, b⟩
    change orderA = orderB ∧ _ at publicCall
    obtain ⟨rfl, sp, input, output, link⟩ := publicCall
    obtain ⟨u, v, events, _, runA, runB⟩ := verified_paired a b left.memory right.memory left.fpcr right.fpcr sp input output link
    exact ⟨u, v, events, (events.map profile).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end kzg_roots_of_unity

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
