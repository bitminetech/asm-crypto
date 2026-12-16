import Proofs.KzgExtendedCells.RISCVAdvance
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
open Crypto.HMACSHA256.RISCV64 (enteredFrame_sp enteredFrame_reg enteredFrame_pc)
open Crypto.RISCV64 (reg_advance)
set_option maxHeartbeats 5000000
theorem Invocation.start {base : Addr} {s : CPU} (c : Invocation base s) :
    Pad base s (saved s) 0 := by
  have arg (r : Reg) (hr : r ≠ 2#5) : (framed 0 s).reg r = s.reg r := by
    rw [(entered_frame_matches s).1]
    exact enteredFrame_reg _ _ _ hr
  refine ⟨?_,?_,⟨?_,?_,?_⟩,?_,?_,?_,?_,fun _ _ => rfl,?_,?_,Padding.start⟩
  · change (framed 0 s).pc + 14#64 = _
    rw [(entered_frame_matches s).1,enteredFrame_pc,c.pc,BitVec.add_assoc];rfl
  · simp (config := {decide := true}) only [saved,reg_advance,reg_put,if_false]
    rw [(entered_frame_matches s).1,enteredFrame_sp];rfl
  case refine_10 =>
    exact fun p hit => c.outside (fun f => c.stackFixed p f hit)
  case refine_11 =>
    intro j hj
    change (framed 0 s).mem.canWrite _ 8 = _
    apply caller_region_write _ _ c.polyValid _ (8 * j) 8 (by change 8*j+8 ≤ 262144;omega)
    intro p hit
    have cell := c.outside (p := p) (fun f => c.stackPoly p ⟨f,hit⟩)
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,Arm64.Memory.perm,cell] using c.polyWrite p hit
  all_goals simp (config := {decide := true}) [saved,reg_advance,reg_put,arg,limb,poly,coeff,RootsOfUnity.outputRegion]
  all_goals exact BitVec.add_comm _ _

end Crypto.Kzg.ExtendedCells.RISCV64
