import Proofs.KzgExtendedCells.ARMDispatch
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
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_readable schedule_permissions)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.Fft (Represents cells Reversed)
variable {base : Word} {s u out : State} {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {m : BitVec 32} (a : Launch c env u tick m)

variable {events : List InstructionObservation} (run : a.Run events out)

 structure AfterFft (base : Word) (s u : State) : Prop where
   stable : Stable base s u
   copies : Copies s u
   pc : u.pc = base + 116#64
   roots : Prefix u.mem (table s).base 8192 8192
   permutation : ∀ t, Reversed (poly s) u.mem t 13 → Represents (cells (poly s) t) (extended (source s))

 include a run
 theorem Launch.pass (p : Ready base s u) :
     AfterFft base s out := by
  have ab := run.result.platform
  have keep := run.result.saved
  have frozen : FixedCPU u out := ⟨ab.1,ab.2.1,ab.2.2.1,ab.2.2.2⟩
  obtain ⟨pc,stack,live,zero⟩ := run.returned a
  refine ⟨⟨stack,live,p.stable.platform.trans frozen,?_,?_,?_,?_⟩,
    ⟨(keep 2).trans p.copies.vals,(keep 3).trans p.copies.roots,(keep 4).trans p.copies.dst⟩,pc,run.roots a,
    fun _ bit => converted (a := table s) p.data a.h.powers (run.answer a) bit⟩
  · exact fun p' h => (run.saved a p' h).trans (p.stable.saved p' h)
  · exact fun _ l => run.fixed a l
  · exact fun p' h g => schedule_readable run.path p' h (p.stable.read p' h g)
  · exact fun p' h => (schedule_permissions run.path p' h).trans (p.stable.perm p' h)


end Crypto.Kzg.ExtendedCells.ARM64
