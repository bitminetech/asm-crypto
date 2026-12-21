import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRealization
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 7500000

namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Baseline
open Crypto.RISCV64 (CPU)
open Crypto.BlsFp12Frobenius.RISCV64 (Observation)
open Native

noncomputable def specification : BorrowedNative where
  State := CPU
  Event := List Observation
  Call := Native.Call
  Environment := Native.Call.Environment
  Profile := fun _ => List Observation → Nat
  scope := fun p => p.info.program.parent
  accesses := List.map Observation.event
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Native.Call.Result
  stepBound := Native.Call.bound
  scheduled := Native.Call.Run
  costed := fun p env profile events out cost => p.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Native.Call.Same

namespace kzg_recover_cells_and_kzg_proofs

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base a env
    obtain ⟨out,_,log,n,run,_,result,_,access,_⟩ := Call.paired a a env env ⟨rfl,rfl,rfl⟩
    refine ⟨out,log,run,n,result,?_⟩
    intro e hit x h
    obtain ⟨item,present,rfl⟩ := List.mem_map.mp h
    exact access e hit item present
  · intro base a b x y same profile
    obtain ⟨u,v,log,_,left,right,_⟩ := Call.paired a b x y same
    exact ⟨u,v,log,_,⟨left,rfl⟩,⟨right,rfl⟩⟩

end kzg_recover_cells_and_kzg_proofs

#print axioms kzg_recover_cells_and_kzg_proofs.equal

end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64
