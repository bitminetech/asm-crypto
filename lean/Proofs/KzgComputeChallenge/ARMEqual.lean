import Proofs.KzgComputeChallenge.ARMPaired
import Proofs.HMACSHA256.BorrowedNative
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeChallenge.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Word) where
  cpu : State
  size : Nat
  rom : Region → Prop
  variant : HashImage
  ready : Invocation rom base cpu size
  loaded : Loaded variant ready

def PublicCall {base : Word} (a b : Call base) :=
  a.size = b.size ∧ a.rom = b.rom ∧ a.variant = b.variant ∧ Public a.cpu b.cpu a.size

structure Ambient {base : Word} (a : Call base) where
  memory : Environment a.rom base a.cpu a.size
  fpcr : BitVec 32

noncomputable def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Ambient
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope c.rom base c.cpu c.size
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick state := env.memory.accesses tick state trivial
  result := fun {_} c => Result c.variant c.ready
  stepBound := fun {base} c => stepBound c.variant base c.cpu c.size
  scheduled := fun {_} c env trace out => Execution c.variant c.ready env.memory env.fpcr trace out
  costed := fun {_} c env profile trace out cost =>
    Execution c.variant c.ready env.memory env.fpcr trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_compute_challenge

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace,out,_,done,_⟩ := paired call.ready call.ready
      env.memory env.memory env.fpcr env.fpcr call.loaded call.loaded ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨out,trace,done.path,done.bound,done.result,fun e he a ha =>
      (List.mem_singleton.mp ha).symm ▸ done.allowed e he⟩
  · intro base a b envA envB shared cost
    change PublicCall a b at shared
    cases a with
    | mk s size rom i c l =>
      cases b with
      | mk t n other j d r =>
        obtain ⟨eq,fixed,variant,same⟩ := shared
        change size = n at eq
        change rom = other at fixed
        change i = j at variant
        subst n
        subst other
        subst j
        obtain ⟨trace,x,y,west,east⟩ :=
          paired c d envA.memory envB.memory envA.fpcr envB.fpcr l r same
        exact ⟨x,y,trace,(trace.map cost).sum,⟨west.path,rfl⟩,⟨east.path,rfl⟩⟩

#print axioms equal
end kzg_compute_challenge

end Crypto.Kzg.ComputeChallenge.ARM64
