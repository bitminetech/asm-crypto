import Proofs.KzgExtendedCells.X86Advance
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
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister)
private theorem framed_reg (s : Cpu) (r : GPR) (outside : GPR.rsp ≠ r) :
    (framed s).regs.get r = s.regs.get r := by
  simp only [framed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister,
    Regs.get_set_ne _ _ _ _ outside]


set_option maxHeartbeats 5000000
theorem Invocation.start {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    Pad profile base s (saved s) 0 := by
  refine ⟨?_,?_,?_,rfl,⟨?_,?_,?_⟩,?_,?_,?_,?_,fun _ _ => rfl,?_,Padding.start⟩
  · change (framed s).rip + 16#64 = _
    rw [framed_pc,c.pc,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) only [saved,stash,Regs.get_set_ne,framed_stack]
  · exact c.live
  case refine_11 =>
    exact fun r l p hit => c.outside (fun f => c.frameFixed _ l p ⟨f,hit⟩)
  all_goals simp (config := {decide := true}) [saved,stash,Regs.get_set_ne,framed_reg,coeff,poly,RootsOfUnity.outputRegion]
  all_goals rfl

end Crypto.Kzg.ExtendedCells.X86_64
