import Proofs.KzgExtendedCells.X86Bridge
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
open Crypto.X86_64 (MemoryEffect)

open Crypto.Kzg.Fft (Represents cells values)
open Crypto.Kzg.RootsOfUnity (Prefix)

def source (s : Cpu) := values (coeff s) (byteView s.mem) 4096

structure Prepared (profile : Profile) (base : Val) (s u : Cpu) : Prop where
  stable : Stable profile base s u
  copies : Copies s u
  pc : u.rip = base + 70#64
  stack : u.regs.get .rsp = s.regs.get .rsp - 56#64
  data : Represents (cells (poly s) (byteView u.mem)) (padded (source s))
  roots : Prefix (byteView u.mem) (table s).base 8192 8192

variable {profile : Profile} {base : Val} {s u : Cpu} {c : Invocation profile base s} {env : Environment c}
    {before trace : Trace}

    {m : Mem} (f : FirstCall c env before m)
    (r : RootsRun c env before.length m trace u)

private theorem rootRegs (base : Val) (s : Cpu) :
    (rootEntry base s).regs.get .rbx = (filled s).regs.get .rbx ∧
    (rootEntry base s).regs.get .rbp = (filled s).regs.get .rbp ∧
    (rootEntry base s).regs.get .r12 = (filled s).regs.get .r12 ∧
    abiPlatform (rootEntry base s) = abiPlatform (filled s) := by
  simp (config := {decide := true}) [rootEntry,rootsEntry,rootsReady,Regs.get_set_ne,abiPlatform]

include r f in
theorem RootsRun.prepared : Prepared profile base s u := by
  have regs := rootRegs base s
  have platform := r.result.platform.trans (regs.2.2.2.trans c.pad.platform)
  have copies : Copies s u :=
    ⟨(r.result.saved ⟨0,by decide⟩).trans (regs.1.trans c.pad.copies.vals),
     (r.result.saved ⟨1,by decide⟩).trans (regs.2.1.trans c.pad.copies.roots),
     (r.result.saved ⟨2,by decide⟩).trans (regs.2.2.1.trans c.pad.copies.dst)⟩
  have stack : u.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [r.result.stack,c.root_entry_stack,childStack]
    rw [show (64#64 : Val) = 56#64 + 8#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]
  have keep (p : Val) (h : (scope profile base s).protected p)
      (off : ¬(rootScope base s).exclusive p) (notLink : ¬(childLink s).Contains p) :
      u.mem.read p = (filled s).mem.read p := by
    refine (r.kept p h off).trans ((f.cells p h).trans ?_)
    simp only [rootEntry,rootsEntry,c.pad.stack,BitVec.sub_sub]
    apply (MemoryEffect.write .q (childStack s) (base+70#64)).frame
    rintro ⟨j,hj,rfl⟩
    apply notLink
    rw [← child_link_base]
    exact caller_region_contains_offset _ (regionSlice_valid _ _ _ c.frame_valid (by change 328+8 ≤ 392;decide)) _ hj
  have space := c.roots_stack_in_frame c.root_entry_stack
  refine ⟨⟨r.result.live,platform,?_,?_⟩,copies,r.result.pc.trans c.root_entry_link,stack,?_,?_⟩
  · intro p h
    refine (keep p (.inr (.inl (c.outer_saves_inside p h))) ?_ (c.saved_not_link h)).trans (c.pad.hold p h)
    rintro (area|dest)
    · rw [roots_stack_partition c.root_entry_stack] at area
      exact regionSlices_disjoint (frame s) 0 328 344 48 c.frame_valid (by decide)
        (by change 344 + 48 ≤ 392; decide) p ⟨area,h⟩
    · exact c.frameTable p ⟨c.outer_saves_inside p h,c.root_table ▸ dest⟩
  · intro b l p h
    refine (keep p (.inl ⟨_,l,h⟩) ?_ (fun t => c.frameFixed _ l p ⟨c.link_in_frame p t,h⟩)).trans (c.pad.fixed _ l p h)
    rintro (area|dest)
    · exact c.frameFixed _ l p ⟨space p area,h⟩
    · exact c.tableFixed _ l p ⟨c.root_table ▸ dest,h⟩
  · apply same_array c.polyValid rfl (c.pad.result.finish c.canonicalInput.rep)
    intro p h
    refine same_cell_of_read (keep p (.inr (.inr (.inr (.inl h)))) ?_ (fun t => c.stackPoly p ⟨c.link_in_frame p t,h⟩))
    rintro (area|dest)
    · exact c.stackPoly p ⟨space p area,h⟩
    · exact c.tablePoly p ⟨c.root_table ▸ dest,h⟩
  · have powers := r.result.written
    rw [c.root_entry_rsi] at powers
    exact powers

end Crypto.Kzg.ExtendedCells.X86_64
