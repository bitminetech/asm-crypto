import Proofs.KzgExtendedCells.ARMBridge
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
open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_permissions schedule_readable)

open Crypto.Kzg.Fft (Represents cells values)
open Crypto.Kzg.RootsOfUnity (Prefix)

def source (s : State) := values (coeff s) s.mem 4096

structure Prepared (base : Word) (s u : State) : Prop where
  stable : Stable base s u
  copies : Copies s u
  pc : u.pc = base + 96#64
  stack : u.sp = localStack s
  data : Represents (cells (poly s) u.mem) (padded (source s))
  roots : Prefix u.mem (table s).base 8192 8192

variable {base : Word} {s u : State} {c : Invocation base s} {env : Environment base s}
    {before trace : Trace}

    {start : State} (f : FirstCall c env before start)
    (r : RootsRun (start := start) c env before.length trace u)

private theorem rootRegs (base : Word) (s : State) :
    (rootEntry base s).readReg64 .x19 = (filled s).readReg64 .x19 ∧
    (rootEntry base s).readReg64 .x20 = (filled s).readReg64 .x20 ∧
    (rootEntry base s).readReg64 .x21 = (filled s).readReg64 .x21 ∧
    (rootEntry base s).readReg64 .x18 = (filled s).readReg64 .x18 :=
  ⟨rfl,rfl,rfl,rfl⟩

include r f in
theorem RootsRun.prepared : Prepared base s u := by
  have regs := rootRegs base s
  have platform : FixedCPU s u :=
    ⟨(r.platform.regs 18#5 rfl).trans (regs.2.2.2.trans c.pad.platform.x18),
      r.platform.vectors.trans c.pad.platform.vectors,r.platform.fpsr.trans c.pad.platform.fpsr,
      r.platform.threadPointer.trans c.pad.platform.tls⟩
  have copies : Copies s u :=
    ⟨(r.saved ⟨2,by decide⟩).trans (regs.1.trans c.pad.copies.vals),
     (r.saved ⟨3,by decide⟩).trans (regs.2.1.trans c.pad.copies.roots),
     (r.saved ⟨4,by decide⟩).trans (regs.2.2.1.trans c.pad.copies.dst)⟩
  have inside := c.root_stack_inside (roots_entry_registers c).2.1
  refine ⟨⟨r.stack,r.live,platform,?_,?_,?_,?_⟩,copies,r.pc,r.stack,?_,r.tablePrefix⟩
  · intro p h
    refine (r.cells p (.inr (.inl (c.saved_inside p h))) ?_).trans (c.pad.hold p h)
    rintro (stack|dest)
    · exact c.lower_stack_avoids_saves stack h
    · exact c.stackTable p ⟨c.saved_inside p h,c.root_output_area ▸ dest⟩
  · intro b l p h
    refine (r.cells p (.inl ⟨_,l,h⟩) ?_).trans (c.root_fixed_cell l h)
    rintro (stack|dest)
    · exact c.stackFixed b l p ⟨inside p stack,h⟩
    · exact c.tableFixed b l p ⟨c.root_output_area ▸ dest,h⟩
  · intro p h g
    exact schedule_readable r.scheduled p h (schedule_readable f.scheduled p h g)
  · intro p h
    exact (schedule_permissions r.scheduled p h).trans (schedule_permissions f.scheduled p h)
  · apply same_array c.polyValid rfl (c.pad.result.finish c.canonicalInput.rep)
    intro p h
    refine r.cells p (.inr (.inr (.inr (.inl h)))) ?_
    rintro (stack|dest)
    · exact c.stackPoly p ⟨inside p stack,h⟩
    · exact c.tablePoly p ⟨c.root_output_area ▸ dest,h⟩

end Crypto.Kzg.ExtendedCells.ARM64
