import Proofs.KzgExtendedCells.X86Pad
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
abbrev padOut := paddedStep
variable {profile : Profile} {base : Val} {s u : Cpu} {i : Nat} (c : Invocation profile base s) (p : Pad profile base s u i)

theorem pad_last (hi : i < 16384) :
    (BitVec.ofNat 64 (8 * (16384 - i)) - 8 = 0) ↔ ¬i+1 < 16384 := by
  rw [index_word i hi,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := current_lt true hi;omega)]
  change 8 * current true i = 0 ↔ _
  simp only [current,ite_true]
  omega

include p in
theorem Pad.position (hi : i < 16384) :
    u.rip = base + 30#64 := by rw [p.pc,if_pos hi]

include p in
theorem Pad.next_pc (hi : i < 16384) :
    (padOut u).rip = base + (if i+1 < 16384 then 30#64 else 52#64) := by
  change (if u.regs.get .rax - 8 = 0 then u.rip + 22 else u.rip) = _
  rw [p.left,p.position hi,BitVec.add_assoc]
  have h := pad_last hi
  split <;> split <;> first | rfl | tauto

include c p in
theorem Pad.next (hi : i < 16384) : Pad profile base s (padOut u) (i+1) := by
  refine ⟨p.next_pc hi,?_,p.live,p.platform,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,p.stored c hi⟩
  · simp (config := {decide := true}) [padOut,paddedStep,Regs.get_set_ne,p.stack]
  · simp (config := {decide := true}) [padOut,paddedStep,Regs.get_set_ne,p.copies.vals]
  · simp (config := {decide := true}) [padOut,paddedStep,Regs.get_set_ne,p.copies.roots]
  · simp (config := {decide := true}) [padOut,paddedStep,Regs.get_set_ne,p.copies.dst]
  · simp (config := {decide := true}) [padOut,paddedStep,Regs.get_set_ne,p.src]
  · simp (config := {decide := true}) [padOut,paddedStep,Regs.get_set_ne,p.low]
  · simp (config := {decide := true}) [padOut,paddedStep,Regs.get_set_ne,p.high]
  · simp only [padOut,paddedStep,Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rdx),Regs.get_set_same,p.left,index_word i hi]
    rfl
  · intro r h
    exact (p.outside c hi r (fun q => c.stackPoly r ⟨c.outer_saves_inside r h,q⟩)).trans (p.hold r h)
  · intro b l r h
    exact (p.outside c hi r (fun q => c.polyFixed b l r ⟨q,h⟩)).trans (p.fixed b l r h)

end Crypto.Kzg.ExtendedCells.X86_64
