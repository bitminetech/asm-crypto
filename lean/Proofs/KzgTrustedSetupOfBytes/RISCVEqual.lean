import Proofs.KzgTrustedSetupOfBytes.RISCVInvocation
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64

open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Baseline
open Crypto.KzgTrustedSetupOfBytes.Image
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Access memoryEvent MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

open Stages

noncomputable def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Stages.Call
  Environment := Stages.Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun p => p.info.sc
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Stages.Call.Result
  stepBound := Stages.Call.bound
  scheduled := Stages.Call.Run
  costed := fun p env profile events out cost => p.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Stages.Call.Same

namespace kzg_trusted_setup_of_bytes

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base a env
    obtain ⟨out,_,log,n,run,_,result,_,access,_⟩ := Call.paired a a env env ⟨rfl,rfl,⟨rfl⟩⟩
    refine ⟨out,log,run,n,result,?_⟩
    intro e hit x h
    obtain ⟨item,present,rfl⟩ := List.mem_map.mp h
    exact access e hit item present
  · intro base a b x y same profile
    obtain ⟨u,v,log,_,left,right,_⟩ := Call.paired a b x y same
    exact ⟨u,v,log,_,⟨left,rfl⟩,⟨right,rfl⟩⟩

end kzg_trusted_setup_of_bytes

#print axioms kzg_trusted_setup_of_bytes.equal

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64
