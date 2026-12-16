import Proofs.KzgExtendedCells.ARMAdvance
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
open Crypto.HMACSHA256.ARM64 (enteredState)
set_option maxHeartbeats 5000000
theorem Invocation.start {base : Word} {s : State} (c : Invocation base s) :
    Pad base s (saved s) 0 := by
  refine ⟨?_,rfl,c.live,⟨?_,rfl,rfl,rfl⟩,⟨?_,?_,?_⟩,?_,?_,?_,?_,fun _ _ => rfl,?_,?_,Padding.start⟩
  · change s.pc + 48#64 = _
    rw [c.pc];rfl
  case refine_10 =>
    intro r l p hit
    have away := caller_outside_delta _ c.saved_valid p (fun q => c.stackFixed _ l p ⟨c.saved_inside p q,hit⟩)
    rw [saved_base] at away
    change (frameMem s 96).cells p = _
    exact writeWords_outside _ _ _ _ _ away
  case refine_11 =>
    intro j hj
    change (frameMem s 96).canWrite _ 8 = _
    rw [frameMem,writeWords_canWrite]
    exact caller_region_write _ _ c.polyValid c.polyWrite (8 * j) 8 (by change 8*j+8 ≤ 262144;omega)
  all_goals simp (config := {decide := true}) [saved,enteredState,State.readReg64,State.writeReg64,State.setMem,State.setPC,Arm64.RegFile.read,Arm64.RegFile.write,Reg.x0,Reg.x1,Reg.x2,Reg.x3,Reg.x9,Reg.x10,Reg.x11,Reg.x18,Reg.x19,Reg.x20,Reg.x21,Reg.x22,Reg.x29,Reg.lr,limb,coeff,poly,RootsOfUnity.outputRegion]
  all_goals rfl

end Crypto.Kzg.ExtendedCells.ARM64
