import Proofs.KzgTrustedSetupOfBytes.X86Invocation

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1100000
namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64
open Stages
open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte platformState Environment byteView ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Included Permits)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)

open Crypto.HMACSHA256 (BorrowedNative)
section
variable [FeatureProfile]

noncomputable def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Stages.Call
  Environment := Stages.Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun p => p.info.sc
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Stages.Call.Result
  stepBound := Stages.Call.bound
  scheduled := Stages.Call.Run
  costed := fun p env profile events out cost => p.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Stages.Call.Same

theorem profile_equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base a env
    obtain ⟨out,_,log,n,run,_,result,_,access,_⟩ := Stages.Call.paired a a env env ⟨rfl,rfl,⟨rfl⟩⟩
    refine ⟨out,log,run,n,result,?_⟩
    intro e hit x h
    obtain rfl := List.mem_singleton.mp h
    exact access e hit
  · intro base a b x y same profile
    obtain ⟨u,v,log,_,left,right,_⟩ := Stages.Call.paired a b x y same
    exact ⟨u,v,log,_,⟨left,rfl⟩,⟨right,rfl⟩⟩
end

namespace kzg_trusted_setup_of_bytes

noncomputable def requirements : Stateless.Requirements := (@specification ⟨false⟩).requirements

theorem equal : Stateless.Equal requirements := @profile_equal ⟨false⟩

end kzg_trusted_setup_of_bytes

namespace ADX.kzg_trusted_setup_of_bytes

noncomputable def requirements : Stateless.Requirements := (@specification ⟨true⟩).requirements

theorem equal : Stateless.Equal requirements := @profile_equal ⟨true⟩

end ADX.kzg_trusted_setup_of_bytes

#print axioms profile_equal
#print axioms kzg_trusted_setup_of_bytes.equal
#print axioms ADX.kzg_trusted_setup_of_bytes.equal

end Crypto.Kzg.TrustedSetupOfBytes.X86_64
