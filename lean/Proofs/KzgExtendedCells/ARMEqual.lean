import Proofs.KzgExtendedCells.ARMComplete
import Proofs.HMACSHA256.BorrowedNative
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.ARM64
open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Arm64 (State Reg)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canWrite)
open Crypto.ARM64.Imported (CPUProjection)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (observedAccessEvent)
def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Ambient
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick state := env.memory.accesses tick state trivial
  result := fun {base} c => Result base c.cpu
  stepBound _ := stepBound
  scheduled := fun {_} c env trace out => Execution c env trace out
  costed := fun {_} c env profile trace out cost => Execution c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_extended_cells

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨_,_,checked,ready⟩ := entry call env
    obtain ⟨trace,out,_,done,_,value,_,run,_⟩ :=
      complete_pair (a := call) (b := call) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ checked checked ready ready
    exact ⟨out,trace,run,done.bound,value,fun e he a ha =>
      (List.mem_singleton.mp ha).symm ▸ done.allowed e he⟩
  · intro base a b envA envB shared cost
    obtain ⟨_,_,_,_,⟨p,left⟩,⟨q,right⟩⟩ := entries envA envB shared
    obtain ⟨trace,x,y,_,_,_,_,west,east⟩ := complete_pair shared p q left right
    exact ⟨x,y,trace,(trace.map cost).sum,⟨west,rfl⟩,⟨east,rfl⟩⟩

#print axioms equal
end kzg_extended_cells
end Crypto.Kzg.ExtendedCells.ARM64
