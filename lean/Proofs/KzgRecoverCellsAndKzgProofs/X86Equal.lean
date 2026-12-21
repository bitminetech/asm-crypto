import Proofs.KzgRecoverCellsAndKzgProofs.X86Realization

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Baseline
open X86
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

section
variable [FeatureProfile]

noncomputable def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Native.Call
  Environment := Native.Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun p => p.info.program.parent
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Native.Call.Result
  stepBound := Native.Call.bound
  scheduled := Native.Call.Run
  costed := fun p env profile events out cost => p.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Native.Call.Same

theorem profile_equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base a env
    obtain ⟨out,_,log,n,run,_,result,_,access,_⟩ := Native.Call.paired a a env env ⟨rfl,rfl,rfl⟩
    refine ⟨out,log,run,n,result,?_⟩
    intro e hit x h
    obtain rfl := List.mem_singleton.mp h
    exact access e hit
  · intro base a b x y same profile
    obtain ⟨u,v,log,_,left,right,_⟩ := Native.Call.paired a b x y same
    exact ⟨u,v,log,_,⟨left,rfl⟩,⟨right,rfl⟩⟩
end

namespace kzg_recover_cells_and_kzg_proofs

noncomputable def requirements : Stateless.Requirements := (@specification ⟨false⟩).requirements

theorem equal : Stateless.Equal requirements := @profile_equal ⟨false⟩

end kzg_recover_cells_and_kzg_proofs

namespace ADX.kzg_recover_cells_and_kzg_proofs

noncomputable def requirements : Stateless.Requirements := (@specification ⟨true⟩).requirements

theorem equal : Stateless.Equal requirements := @profile_equal ⟨true⟩

end ADX.kzg_recover_cells_and_kzg_proofs

#print axioms profile_equal
#print axioms kzg_recover_cells_and_kzg_proofs.equal
#print axioms ADX.kzg_recover_cells_and_kzg_proofs.equal

end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64
