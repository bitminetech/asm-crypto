import Proofs.KzgExtendedCells.X86Dispatch
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ExtendedCells.X86_64
open X86
open Crypto.X86_64 (Event)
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
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.Fft (Represents cells Reversed)
variable {profile : Profile} {base : Val} {s u out : Cpu} {c : Invocation profile base s} {env : Environment c}
    {tick : Nat} (a : Launch c env u tick)

variable {events : List Event} (run : a.Run events out)

 structure AfterFft (profile : Profile) (base : Val) (s u : Cpu) : Prop where
   stable : Stable profile base s u
   copies : Copies s u
   pc : u.rip = base + 95#64
   roots : Prefix (byteView u.mem) (table s).base 8192 8192
   permutation : ∀ t, Reversed (poly s) (byteView u.mem) t 13 → Represents (cells (poly s) t) (extended (source s))
   stack : u.regs.get .rsp = s.regs.get .rsp - 56#64

 include a run
 theorem Launch.pass (p : Ready profile base s u) :
     AfterFft profile base s out := by
  have keep := run.result.saved
  obtain ⟨pc,stack,live,zero⟩ := run.returned a
  refine ⟨⟨live,run.result.platform.trans p.stable.platform,?_,?_⟩,
    ⟨(keep 0).trans p.copies.vals,(keep 1).trans p.copies.roots,(keep 2).trans p.copies.dst⟩,pc,run.roots a,
    fun _ bit => converted (a := table s) p.data a.h.powers (run.answer a) bit,stack⟩
  · exact fun p' h => (run.saved a p' h).trans (p.stable.saved p' h)
  · exact fun _ l => run.fixed a l

end Crypto.Kzg.ExtendedCells.X86_64
