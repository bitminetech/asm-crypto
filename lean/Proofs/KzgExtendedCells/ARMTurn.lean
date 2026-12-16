import Proofs.KzgExtendedCells.ARMPass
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

open Crypto.Kzg.Fft (Represents cells Reversed)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.KzgBitReversal (address_in_arena reversed address)
open Crypto.ARM64.Imported (read8_of_cell)


structure Turn (base : Word) (s u : State) : Prop where
  stable : Stable base s u
  copies : Copies s u
  pc : u.pc = reversalBase base
  dest : u.readReg64 .x0 = s.readReg64 .x1
  order : u.readReg64 .x1 = inputAddress base arm64ReversalOrderDelta
  stride : u.readReg64 .x2 = inputAddress base arm64ReversalStrideDelta
  link : u.readReg64 .lr = base + 132#64
  roots : Prefix u.mem (table s).base 8192 8192
  permutation : ∀ t, Reversed (poly s) u.mem t 13 → Represents (cells (poly s) t) (extended (source s))

variable {base : Word} {s u : State}

theorem AfterFft.turn (c : Invocation base s) (env : Environment base s) (tick : Nat)
    (p : AfterFft base s u) :
    ∃ out, Step env tick u (reversalTrace base (localStack s)) out ∧ Turn base s out := by
  have h := p.stable
  have serial := reversal_path p.pc (h.loaded c) h.live
  rw [h.stack] at serial
  obtain ⟨out,step,proj,mem⟩ := move env tick serial (reversal_owned c _)
  have fixed : FixedCPU u (reversalEntry base u) := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨stable,same⟩ := h.through c step proj mem rfl rfl fixed rfl
  obtain ⟨loc,_,_,regs⟩ := project proj
  have powers := prefix_cells c.tableValid p.roots same.tableEq
  have data (after : Arm64.Memory) (bit : Reversed (poly s) out.mem after 13) :
      Represents (cells (poly s) after) (extended (source s)) := by
    apply p.permutation
    funext i j
    exact (congrFun (congrFun bit i) j).trans (read8_of_cell _ (same.polyEq _
      (address_in_arena (base := (poly s).base) (bits := 13) (stride := 32) c.polyValid (reversed 13 i) j)))
  have site : u.pc - 116#64 = base := by rw [p.pc,BitVec.add_sub_cancel]
  refine ⟨_,step,stable,⟨?_,?_,?_⟩,loc,?_,?_,?_,?_,powers,data⟩
  all_goals rw [regs]
  · exact p.copies.vals
  · exact p.copies.roots
  · exact p.copies.dst
  · exact p.copies.vals
  · change inputAddress (u.pc - 116#64) arm64ReversalOrderDelta = _
    rw [site]
  · change inputAddress (u.pc - 116#64) arm64ReversalStrideDelta = _
    rw [site]
  · rfl

end Crypto.Kzg.ExtendedCells.ARM64
