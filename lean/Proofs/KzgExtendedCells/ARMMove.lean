import Proofs.KzgExtendedCells.ARMCursor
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
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.ARM64.Imported (InstructionObservation)

variable {base : Word} {s u out : State} {i tick : Nat} (c : Invocation base s) (env : Environment base s)

include c env in
theorem Transformed.beginLoop
    (p : Transformed base s u) :
    ∃ out, Step env tick u (initTrace base (localStack s)) out ∧ Loop base s out 0 := by
  have h := p.stable
  have serial := init_path p.pc (h.loaded c) h.live
  rw [h.stack] at serial
  obtain ⟨out,step,proj,mem⟩ := move env tick serial (init_owned c _)
  have fixed : FixedCPU u (initOut u) := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨stable,same⟩ := h.through c step proj mem rfl rfl fixed rfl
  obtain ⟨loc,_,_,regs⟩ := project proj
  have start : Written (output s) u.mem (extended (source s)) 0 := fun j hj => by omega
  have payload : Payload base s u 0 := ⟨h,p.roots,p.data,start⟩
  refine ⟨_,step,payload.keep c stable same,⟨?_,?_,?_⟩,?_,by omega⟩
  all_goals try rw [regs]
  · simpa [slot,regionSlice] using p.copies.vals
  · simpa [slot,regionSlice] using p.copies.dst
  · rfl
  · apply loc.trans
    change u.pc + 4#64 = base + 136#64
    rw [p.pc,BitVec.add_assoc];rfl

include c env in
theorem Loop.issue
    (p : Loop base s u i) (hi : i < 8192) :
    ∃ out, Step env tick u (encodeTrace base (localStack s)) out ∧ Issued base s out i := by
  have h := p.payload.stable
  have pos : u.pc = base + 136#64 := by rw [p.pc,position,if_pos hi]
  have serial := encode_path pos (h.loaded c) h.live
  rw [h.stack] at serial
  obtain ⟨out,step,proj,mem⟩ := move env tick serial (encode_owned c _)
  have fixed : FixedCPU u (encodeEntry base u) := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨stable,same⟩ := h.through c step proj mem rfl rfl fixed rfl
  obtain ⟨loc,_,_,regs⟩ := project proj
  have write (p : Word) (hp : (scope base s).protected p) (w : s.mem.canWrite p 1 = true) :
      out.mem.canWrite p 1 = true := by
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,stable.perm p hp] using w
  refine ⟨_,step,p.payload.keep c stable same,⟨?_,?_,?_⟩,
    ⟨hi,loc,stable.live,?_,stable.stack,?_,?_,stable.fixed,stable.read,write⟩⟩
  all_goals rw [regs]
  all_goals first | exact p.cursor.src | exact p.cursor.dst | exact p.cursor.left | rfl

include c env in
theorem Encoded.advance
    (p : Encoded base s u i) (hi : i < 8192) :
    ∃ out, Step env tick u (nextTrace base (localStack s) (position base (i+1))) out ∧ Loop base s out (i+1) := by
  have h := p.payload.stable
  have serial := next_path p.pc (h.loaded c) h.live
  rw [h.stack,p.next_pc hi] at serial
  obtain ⟨out,step,proj,mem⟩ := move env tick serial (next_owned c _ _)
  have fixed : FixedCPU u (nextOut u) := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨stable,same⟩ := h.through c step proj mem rfl rfl fixed rfl
  obtain ⟨loc,_,_,regs⟩ := project proj
  refine ⟨_,step,p.payload.keep c stable same,⟨?_,?_,?_⟩,loc.trans (p.next_pc hi),?_⟩
  · rw [regs]
    change u.readReg64 .x19 + 32#64 = _
    rw [p.cursor.src,advance_slot]
  · rw [regs]
    change u.readReg64 .x21 + 32#64 = _
    rw [p.cursor.dst,advance_slot]
  · rw [regs]
    change u.readReg64 .x22 - 1 = _
    rw [p.cursor.left,count_dec hi]
  · intro _
    rw [regs]
    exact p.zero

end Crypto.Kzg.ExtendedCells.ARM64
