import Proofs.KzgFk20.ARMHistory
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

namespace Crypto.Kzg.Fk20.ARM64
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open EthLib.Cryptography.Kzg (TrustedSetup)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)

structure Call (base : Address) where
  cpu : State
  world : Session
  side : Bool
  rom : Region → Prop
  setup : TrustedSetup
  base_eq : world.base = base
  resources : Session.Admission rom world side setup cpu
  boundary : Session.Boundary rom world side cpu
  code : Session.Protected rom world

variable {base : Address}

abbrev Call.Environment (c : Call base) := Session.Ambient c.rom c.world

def SameCaller (a b : Call base) :=
  a.world = b.world ∧ a.rom = b.rom ∧
  a.world.req.coefficients (view a.cpu) = b.world.req.coefficients (view b.cpu) ∧ a.cpu.readReg64 .lr = b.cpu.readReg64 .lr

def ScheduledResult (c : Call base) (out : State) := Session.Outcome c.rom c.world c.setup c.cpu out
def Execution (c : Call base) (env : c.Environment) (events : Events) (out : State) :=
  Session.Execution c.rom c.world c.side c.setup c.cpu env events out

theorem scheduled_pair (a b : Call base) (ea : a.Environment) (eb : b.Environment)
    (same : SameCaller a b) :
    ∃ x y es, Execution a ea es x ∧ Execution b eb es y ∧
      es.length ≤ Session.instructionBound ∧ ScheduledResult a x ∧ ScheduledResult b y ∧ Session.Allowed a.rom a.world es := by
  cases a with
  | mk s w side rom st _ c left held =>
    cases b with
    | mk t v side' other st' _ d right _ =>
      obtain ⟨eq,im,xs,back⟩ := same
      change w = v at eq
      change rom = other at im
      subst v other
      exact Session.scheduled_pair c d left right held ea eb xs back

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun c => c.world.area c.rom
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.schedule.event
  permittedEnvironment env i s := env.schedule.accesses i s trivial
  result := ScheduledResult
  stepBound _ := Session.instructionBound
  scheduled := Execution
  costed := fun c env profile events out cost => Execution c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace kzg_fk20

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out,_,e,run,_,n,result,_,rights⟩ := scheduled_pair c c env env ⟨rfl,rfl,rfl,rfl⟩
    refine ⟨out,e,run,n,result,?_⟩
    intro observed hit access present
    exact (List.mem_singleton.mp present).symm ▸ rights observed hit
  · intro base a b ea eb same profile
    obtain ⟨x,y,e,left,right,_⟩ := scheduled_pair a b ea eb same
    exact ⟨x,y,e,(e.map profile).sum,⟨left,rfl⟩,⟨right,rfl⟩⟩

#print axioms equal
end kzg_fk20

end Crypto.Kzg.Fk20.ARM64
