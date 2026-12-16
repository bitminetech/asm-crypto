import Proofs.KzgExtendedCells.X86Complete
import Proofs.HMACSHA256.BorrowedNative
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read abiPlatform)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_stack framed_pc)
open Crypto.X86_64 (byteView_write64)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta canRead_cells_eq canWrite_cells_eq
  canWrite_write64)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.X86_64 (Event)
open Crypto.Baseline (BorrowScope AccessEvent CallAccess)
open Crypto.X86_64 (ReportedAccess)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
def specification (profile : Profile) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call profile
  Environment := fun {_} c => Environment c.ready
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope profile base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c => Result profile base c.cpu
  stepBound _ := stepBound
  scheduled := fun {_} c env trace out => Scheduled c env trace out
  costed := fun {_} c env profile trace out cost => Scheduled c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_extended_cells

def requirements (profile : Profile) : Stateless.Requirements := (specification profile).requirements

theorem equal (profile : Profile) : Stateless.Equal (requirements profile) := by
  refine (specification profile).equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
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
end Crypto.Kzg.ExtendedCells.X86_64
