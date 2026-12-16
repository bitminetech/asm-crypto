import Proofs.KzgExtendedCells.ARMMove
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
variable {base : Word} {s u out : State} {c : Invocation base s} {env : Environment base s}
    {i tick : Nat} {m : BitVec 32} (a : Encoding c env u i tick m)

variable {events : List InstructionObservation} (run : a.Run events out)
include a run

open Crypto.Kzg.Domain.Qualified.ARM64 (schedule_readable schedule_permissions)

theorem Encoding.Run.write (p : Issued base s u i) : Encoded base s out i := by
  have h := p.payload.stable
  have keep (q : Word) (held : (scope base s).protected q)
      (off : ¬(frame s).Contains q) (away : ¬(output s).Contains q) :=
    run.preserve a q held (fun st => off (a.h.stack_inside c _ st)) away
  have roots : Prefix out.mem (table s).base 8192 8192 := by
    apply prefix_cells c.tableValid p.payload.roots
    intro q hit

    exact keep _ (.inr (.inr (.inl hit))) (fun st => c.stackTable _ ⟨st,hit⟩)
      (fun dst => c.outputTable _ ⟨dst,hit⟩)
  have data : Represents (cells (poly s) out.mem) (extended (source s)) := by
    apply same_array c.polyValid rfl p.payload.data
    intro q hit

    exact keep _ (.inr (.inr (.inr (.inl hit)))) (fun st => c.stackPoly _ ⟨st,hit⟩)
      (fun dst => c.outputPoly _ ⟨dst,hit⟩)
  have written := run.advance a p.payload.data p.payload.written
  have saved : ∀ q, (savedArea s).Contains q → out.mem.cells q = (frameMem s 96).cells q := by
    intro q hit
    have f := c.saved_inside q hit
    exact (run.preserve a q (.inr (.inl f)) (a.h.stack_away c q hit)
      (fun dst => c.stackOutput _ ⟨f,dst⟩)).trans (h.saved _ hit)
  have ab := run.result.abi
  have preserve (j : Fin 13) := congrFun ab.nonvolatile j
  have frozen : FixedCPU u out := ⟨preserve 0,ab.vectors,ab.fpsr,ab.threadPointer⟩
  refine ⟨⟨⟨ab.stack.trans h.stack,run.result.running,h.platform.trans frozen,saved,?_,?_,?_⟩,
    roots,data,written⟩,⟨(preserve 1).trans p.cursor.src,(preserve 3).trans p.cursor.dst,
    (preserve 4).trans p.cursor.left⟩,run.result.returns.trans a.h.link,run.result.returnStatus⟩
  · intro r l q hit
    exact (keep _ (.inl ⟨_,l,hit⟩) (fun st => c.stackFixed _ l _ ⟨st,hit⟩)
      (fun dst => c.outputFixed _ l _ ⟨dst,hit⟩)).trans (h.fixed _ l _ hit)
  · exact fun q g ok => schedule_readable run.path q g (h.read q g ok)
  · exact fun q g => (schedule_permissions run.path q g).trans (h.perm q g)

end Crypto.Kzg.ExtendedCells.ARM64
