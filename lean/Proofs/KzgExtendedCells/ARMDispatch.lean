import Proofs.KzgExtendedCells.ARMPrepared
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

open Crypto.Kzg.Fft (Represents cells)

structure Ready (base : Word) (s u : State) : Prop where
  stable : Stable base s u
  copies : Copies s u
  h : Handoff base s u
  data : Represents (cells (poly s) u.mem) (padded (source s))

variable {base : Word} {s u : State}

theorem Prepared.dispatch (c : Invocation base s) (env : Environment base s) (tick : Nat)
    (p : Prepared base s u) :
    ∃ out, Step env tick u (fftTrace base (localStack s)) out ∧ Ready base s out := by
  have h := p.stable
  have serial := fft_path p.pc (h.loaded c) h.live
  rw [h.stack] at serial
  obtain ⟨out,step,proj,mem⟩ := move env tick serial (fft_owned c _)
  have fixed : FixedCPU u (fftEntry base u) := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨stable,same⟩ := h.through c step proj mem rfl rfl fixed rfl
  obtain ⟨loc,_,_,regs⟩ := project proj
  have data := same_array c.polyValid rfl p.data same.polyEq
  have powers := prefix_cells c.tableValid p.roots same.tableEq
  have site : u.pc - 96#64 = base := by rw [p.pc,BitVec.add_sub_cancel]
  refine ⟨_,step,stable,⟨?_,?_,?_⟩,⟨loc,stable.stack,?_,?_,?_,?_,?_,stable.live,stable.fixed,stable.read,
    stable.perm,canonical_array data,powers⟩,data⟩
  all_goals rw [regs]
  · exact p.copies.vals
  · exact p.copies.roots
  · exact p.copies.dst
  · exact p.copies.vals
  · change inputAddress (u.pc - 96#64) arm64ReversalOrderDelta = _
    rw [site]
  · exact p.copies.roots
  · change inputAddress (u.pc - 96#64) arm64InverseDelta = _
    rw [site];rfl
  · rfl

end Crypto.Kzg.ExtendedCells.ARM64
