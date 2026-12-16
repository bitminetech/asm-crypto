import Proofs.KzgExtendedCells.RISCVPad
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
abbrev padOut := paddedStep
variable {base : Addr} {s u : CPU} {i : Nat} (c : Invocation base s) (p : Pad base s u i)

theorem pad_last (hi : i < 16384) :
    (BitVec.ofNat 64 ((16384 - i)) - 1 = 0) ↔ ¬i+1 < 16384 := by
  rw [count_dec hi,count_end (by decide)]
  omega

include p in
theorem Pad.position (hi : i < 16384) :
    u.pc = base + 42#64 := by rw [p.pc,if_pos hi]

include p in
theorem Pad.next_pc (hi : i < 16384) :
    (padOut u).pc = base + (if i+1 < 16384 then 42#64 else 60#64) := by
  change (if u.reg 15#5 - 1 = 0 then u.pc + 18 else u.pc) = _
  rw [p.left,p.position hi,BitVec.add_assoc]
  have h := pad_last hi
  split <;> split <;> first | rfl | tauto

private theorem pad_regs (u : CPU) (r : Reg) :
    (padOut u).reg r = (((((u.put 13#5 (u.mem.read64 (u.reg 10#5))).put 10#5 (u.reg 10#5 + 8)).put
      11#5 (u.reg 11#5 + 8)).put 14#5 (u.reg 14#5 + 8)).put 15#5 (u.reg 15#5 - 1)).reg r := rfl

include c p in
theorem Pad.next (hi : i < 16384) : Pad base s (padOut u) (i+1) := by
  refine ⟨p.next_pc hi,?_,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,p.stored c hi⟩
  · rw [pad_regs];simp (config := {decide := true}) [reg_put,p.stack]
  · rw [pad_regs];simp (config := {decide := true}) [reg_put,p.copies.vals]
  · rw [pad_regs];simp (config := {decide := true}) [reg_put,p.copies.roots]
  · rw [pad_regs];simp (config := {decide := true}) [reg_put,p.copies.dst]
  · rw [pad_regs];simp (config := {decide := true}) [reg_put,p.src,limb_next];exact limb_next _ _
  · rw [pad_regs];simp (config := {decide := true}) [reg_put,p.low,limb_next];exact limb_next _ _
  · rw [pad_regs];simp (config := {decide := true}) [reg_put,p.high,limb_next,Nat.add_assoc];exact limb_next _ _
  · rw [pad_regs];simp (config := {decide := true}) [reg_put,p.left,count_dec hi];rw [show 16383 - i = 16384 - (i+1) by omega];exact count_dec hi
  · intro r h
    exact (p.outside c hi r (fun q => c.stackPoly r ⟨c.saves_inside r h,q⟩)).trans (p.hold r h)
  · intro r h
    exact (p.outside c hi r (fun q => c.polyFixed r q h)).trans (p.fixed r h)
  · intro j hj
    change (padMem u).canWrite _ 8 = true
    rw [padMem,canWrite_write64,canWrite_write64]
    exact p.write j hj

end Crypto.Kzg.ExtendedCells.RISCV64
