import Proofs.BlsPairingCheck.X86Invocation
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Baseline
open Crypto.BlsPairingCheck.Image
open Crypto.Keccak256 (byteLength)
open X86
open Crypto.X86_64 (Event platformState Environment byteView ReportedAccess savedReg)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
section
variable [FeatureProfile]

noncomputable def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun p => p.sc
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Call.Result
  stepBound := Call.bound
  scheduled := Call.Run
  costed := fun p env profile events out cost => p.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Call.Same

theorem profile_equal : Stateless.Equal specification.requirements := by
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
end

namespace bls_pairing_check

noncomputable def requirements : Stateless.Requirements := (@specification ⟨false⟩).requirements

theorem equal : Stateless.Equal requirements := @profile_equal ⟨false⟩

end bls_pairing_check

namespace ADX.bls_pairing_check

noncomputable def requirements : Stateless.Requirements := (@specification ⟨true⟩).requirements

theorem equal : Stateless.Equal requirements := @profile_equal ⟨true⟩

end ADX.bls_pairing_check

#print axioms profile_equal
#print axioms bls_pairing_check.equal
#print axioms ADX.bls_pairing_check.equal

end Crypto.BlsPairingCheck.X86_64
