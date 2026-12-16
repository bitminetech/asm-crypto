import Proofs.KzgExtendedCells.X86Move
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
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.X86_64 (Event)
variable {profile : Profile} {base : Val} {s u out : Cpu} {c : Invocation profile base s} {env : Environment c}
    {i tick : Nat} (a : Encoding c env u i tick)

variable {events : List Event} (run : a.Run events out)
include a run


theorem Encoding.Run.write (p : Issued profile base s u i) : Encoded profile base s out i := by
  have h := p.payload.stable
  have keep (q : Val) (held : (scope profile base s).protected q)
      (off : ¬(frame s).Contains q) (away : ¬(output s).Contains q) :=
    run.preserve a q held (fun st => off (a.h.stack_inside c _ st)) away
  have roots : Prefix (byteView out.mem) (table s).base 8192 8192 := by
    apply prefix_cells c.tableValid p.payload.roots
    intro q hit
    apply same_cell_of_read
    exact keep _ (.inr (.inr (.inl hit))) (fun st => c.frameTable _ ⟨st,hit⟩)
      (fun dst => c.outputTable _ ⟨dst,hit⟩)
  have data : Represents (cells (poly s) (byteView out.mem)) (extended (source s)) := by
    apply same_array c.polyValid rfl p.payload.data
    intro q hit
    apply same_cell_of_read
    exact keep _ (.inr (.inr (.inr (.inl hit)))) (fun st => c.stackPoly _ ⟨st,hit⟩)
      (fun dst => c.outputPoly _ ⟨dst,hit⟩)
  have written := run.advance a p.payload.data p.payload.written
  have saved : ∀ q, (outerSaves s).Contains q → out.mem.read q = (framed s).mem.read q := by
    intro q hit
    have f := c.outer_saves_inside q hit
    exact (run.preserve a q (.inr (.inl f)) (a.h.stack_away c q hit)
      (fun dst => c.stackOutput _ ⟨f,dst⟩)).trans (h.saved _ hit)
  have preserve := run.result.saved
  have plat : abiPlatform out = abiPlatform u :=
    congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) run.result.platform
  refine ⟨⟨⟨run.result.live,plat.trans h.platform,saved,?_⟩,roots,data,written⟩,
    ⟨(preserve 0).trans p.cursor.src,(preserve 2).trans p.cursor.dst,(preserve 3).trans p.cursor.left⟩,
    run.result.pc.trans a.h.link,run.result.returnStatus,?_⟩
  · intro r l q hit
    exact (keep _ (.inl ⟨_,l,hit⟩) (fun st => c.frameFixed _ l _ ⟨st,hit⟩)
      (fun dst => c.outputFixed _ l _ ⟨dst,hit⟩)).trans (h.fixed _ l _ hit)
  · apply run.result.stack.trans
    change u.regs.get .rsp + 8#64 = _
    rw [a.h.stack,childStack,show (64#64 : Val) = 56#64 + 8#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]

end Crypto.Kzg.ExtendedCells.X86_64
