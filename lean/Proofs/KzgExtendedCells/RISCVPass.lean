import Proofs.KzgExtendedCells.RISCVDispatch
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
open Crypto.RISCV64.SailPort
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.Fft (Represents cells Reversed)
variable {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}
    {tick : Nat} {m : Machine} (a : Launch c env u tick m)

variable {events : List (List Access)} (run : a.Run events out)

 structure AfterFft (base : Addr) (s u : CPU) : Prop where
   stable : Stable base s u
   copies : Copies s u
   pc : u.pc = base + 100#64
   roots : Prefix u.mem (table s).base 8192 8192
   permutation : ∀ t, Reversed (poly s) u.mem t 13 → Represents (cells (poly s) t) (extended (source s))

 include a run
 theorem Launch.pass (p : Ready base s u) :
     ∃ n, Fft.RISCV64.SailRun u.pc env.schedule tick m u events n out ∧
      Crypto.BlsClearCofactor.RISCV64.Retirement env.schedule tick m u events n out ∧
      StateAgrees n out ∧ SystemRegistersAgree m n ∧ AfterFft base s out := by
  have keep := run.result.saved
  obtain ⟨pc,stack,zero⟩ := run.returned a
  obtain ⟨n,sail,retire,state,sys⟩ := run.path
  refine ⟨n,sail,retire,state,sys,⟨stack,run.result.gp.trans p.stable.gp,run.result.tp.trans p.stable.tp,?_,?_,?_⟩,
    ⟨(keep 2).trans p.copies.vals,(keep 3).trans p.copies.roots,(keep 4).trans p.copies.dst⟩,pc,run.roots a,
    fun _ bit => converted (a := table s) p.data a.h.powers (run.answer a) bit⟩
  · exact fun p' h => (run.saved a p' h).trans (p.stable.saved p' h)
  · exact Launch.Run.fixed a run
  · exact fun i hi ok => fft_permissions (env := env) sail i hi (p.stable.grants i hi ok)

end Crypto.Kzg.ExtendedCells.RISCV64
