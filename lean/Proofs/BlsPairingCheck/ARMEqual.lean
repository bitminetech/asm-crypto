import Proofs.BlsPairingCheck.ARMInvocation
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Baseline
open Crypto.BlsPairingCheck.Image
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent BorrowEnvironment ModeledCPUABI)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
local notation "Machine" => Crypto.ARM64.CallFrame.State

noncomputable def specification : BorrowedNative where
  State := Machine
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun p => p.sc
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := Call.Result
  stepBound := Call.bound
  scheduled := Call.Run
  costed := fun p env profile events out cost => p.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Call.Same

namespace bls_pairing_check

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base a env
    obtain ⟨out,_,log,n,run,_,result,_,access,_⟩ := Call.paired a a env env ⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩
    refine ⟨out,log,run,n,result,?_⟩
    intro e hit x h
    obtain rfl := List.mem_singleton.mp h
    exact access e hit
  · intro base a b x y same profile
    obtain ⟨u,v,log,_,left,right,_⟩ := Call.paired a b x y same
    exact ⟨u,v,log,_,⟨left,rfl⟩,⟨right,rfl⟩⟩

end bls_pairing_check

#print axioms bls_pairing_check.equal

end Crypto.BlsPairingCheck.ARM64
