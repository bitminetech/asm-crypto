import Proofs.KzgExtendedCells.RISCVComplete
import Proofs.HMACSHA256.BorrowedNative
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Reg reg_put Access memoryEvent)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.RISCV64 (memoryEvent)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := fun {base} c => Environment base c.cpu
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c => Result base c.cpu
  stepBound _ := stepBound
  scheduled := fun {_} c env trace out => SailExecution c env trace out
  costed := fun {_} c env profile trace out cost => SailExecution c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_extended_cells

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨_,_,_,checked,ready⟩ := entry call env
    obtain ⟨trace,_,_,out,_,done,_,value,_,run,_⟩ :=
      complete_pair (a := call) (b := call) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ checked checked ready ready
    refine ⟨out,trace,run,done.bound,value,fun e he a ha => ?_⟩
    obtain ⟨access,present,rfl⟩ := List.mem_map.mp ha
    exact done.allowed e he access present
  · intro base a b envA envB shared cost
    obtain ⟨_,_,_,_,_,_,⟨p,left⟩,⟨q,right⟩⟩ := entries envA envB shared
    obtain ⟨trace,_,_,x,y,_,_,_,_,west,east⟩ := complete_pair shared p q left right
    exact ⟨x,y,trace,(trace.map cost).sum,⟨west,rfl⟩,⟨east,rfl⟩⟩

#print axioms equal
end kzg_extended_cells
end Crypto.Kzg.ExtendedCells.RISCV64
