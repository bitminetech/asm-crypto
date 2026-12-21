import Proofs.KzgRecoverCellsAndKzgProofs.ARMRealization

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)
local notation "Machine" => Crypto.ARM64.CallFrame.State

noncomputable def specification : BorrowedNative where
  State := Machine
  Event := InstructionObservation
  Call := Native.Call
  Environment := Native.Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun p => p.info.program.parent
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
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
    obtain ⟨out,_,log,n,run,_,result,_,access,_⟩ := Native.Call.paired a a env env ⟨rfl,rfl,rfl⟩
    refine ⟨out,log,run,n,result,?_⟩
    intro e hit x h
    obtain rfl := List.mem_singleton.mp h
    exact access e hit
  · intro base a b x y same profile
    obtain ⟨u,v,log,_,left,right,_⟩ := Native.Call.paired a b x y same
    exact ⟨u,v,log,_,⟨left,rfl⟩,⟨right,rfl⟩⟩

end kzg_recover_cells_and_kzg_proofs

#print axioms kzg_recover_cells_and_kzg_proofs.equal

end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64
