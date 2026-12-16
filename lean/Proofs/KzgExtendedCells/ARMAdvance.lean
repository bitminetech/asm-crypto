import Proofs.KzgExtendedCells.ARMPad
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
open Crypto.ChaCha20.ARM64 (execute)
def padOut (u : State) := (paddedStep u).setPC
  (if u.readReg64 .x10 - 1 = 0 then u.pc + 32 else u.pc)

theorem padAfter (u : State) : execute padBranch (paddedStep u) = padOut u := by
  rw [pad_branch]
  have ctr : (paddedStep u).readReg64 .x10 = u.readReg64 .x10 - 1 := rfl
  have atPC : (paddedStep u).pc = u.pc + 28 := rfl
  rw [ctr,atPC,BitVec.add_sub_cancel,BitVec.add_assoc]
  rfl

variable {base : Word} {s u : State} {i : Nat} (c : Invocation base s) (p : Pad base s u i)

theorem pad_last (hi : i < 16384) :
    (BitVec.ofNat 64 ((16384 - i)) - 1 = 0) ↔ ¬i+1 < 16384 := by
  rw [count_dec hi,count_end (by decide)]
  omega

include p in
theorem Pad.position (hi : i < 16384) :
    u.pc = base + 48#64 := by rw [p.pc,if_pos hi]

include p in
theorem Pad.next_pc (hi : i < 16384) :
    (padOut u).pc = base + (if i+1 < 16384 then 48#64 else 80#64) := by
  change (if u.readReg64 .x10 - 1 = 0 then u.pc + 32 else u.pc) = _
  rw [p.left,p.position hi,BitVec.add_assoc]
  have h := pad_last hi
  split <;> split <;> first | rfl | tauto

include c p in
theorem Pad.next (hi : i < 16384) : Pad base s (padOut u) (i+1) := by
  refine ⟨p.next_pc hi,?_,p.live,?_,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,p.stored c hi⟩
  · exact p.stack
  · exact ⟨p.platform.x18,p.platform.vectors,p.platform.fpsr,p.platform.tls⟩
  · exact p.copies.vals
  · exact p.copies.roots
  · exact p.copies.dst
  · exact (congrArg (· + 8) p.src).trans (limb_next _ _)
  · exact (congrArg (· + 8) p.low).trans (limb_next _ _)
  · exact (congrArg (· + 8) p.high).trans (limb_next _ _)
  · exact (congrArg (· - 1) p.left).trans (count_dec hi)
  · intro r h
    exact (p.outside c hi r (fun q => c.stackPoly r ⟨c.saved_inside r h,q⟩)).trans (p.hold r h)
  · intro b l r h
    exact (p.outside c hi r (fun q => c.polyFixed b l r ⟨q,h⟩)).trans (p.fixed b l r h)
  · intro j hj
    change (padMem u).canWrite _ 8 = true
    rw [padMem,canWrite_write64,canWrite_write64]
    exact p.write j hj

end Crypto.Kzg.ExtendedCells.ARM64
