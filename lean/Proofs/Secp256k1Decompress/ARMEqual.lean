import Proofs.Secp256k1Decompress.ARMScheduled

namespace Crypto.Secp256k1.Decompress.ARM64

open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection InstructionObservation ModeledCPUABI SameCellsOn
  nonvolatile observedAccessEvent projection_read64 caller_region_contains_offset read8_of_cell)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions savedRegister decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (callerLeave modeled_abi_from_saved)
open Crypto.Baseline

set_option maxRecDepth 23000
set_option maxHeartbeats 240000

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => borrowScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.accesses tick cpu trivial
  result := Outcome
  stepBound _ := stepBound
  scheduled := fun {base} c env events out => Executed c env events out
  costed := fun {base} c env _ events out cost =>
    Executed c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace secp256k1_decompress

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨u,events,path,result,bound⟩ := c.invocation.full
    obtain ⟨actual,scheduled,correct,access⟩ := realize c env path result.before result.after
    exact ⟨actual,events,scheduled,bound,correct,fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨_,_,events,pathA,pathB⟩ := paired a.invocation b.invocation same
    obtain ⟨outA,ranA,_,_⟩ := pathA.scheduled envA a.permissions 0 a.cpu rfl (fun _ _ => rfl)
    obtain ⟨outB,ranB,_,_⟩ := pathB.scheduled envB b.permissions 0 b.cpu rfl (fun _ _ => rfl)
    exact ⟨outA,outB,events,events.length,⟨⟨ranA,scheduled_fpcr a envA ranA⟩,rfl⟩,
      ⟨⟨ranB,scheduled_fpcr b envB ranB⟩,rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_decompress

end Crypto.Secp256k1.Decompress.ARM64
