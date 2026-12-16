import Proofs.KzgExtendedCells.RISCVMove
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
open Crypto.Kzg.Fft (Represents cells)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.Kzg.BatchInverse (slot)
open Crypto.RISCV64.SailPort
variable {base : Addr} {s u out : CPU} {c : Invocation base s} {env : Environment base s}
    {i tick : Nat} {m : Machine} (a : Encoding c env u i tick m)

variable {events : List (List Access)} {last : Machine} (run : a.Run events last out)
include a run


omit a run in
private theorem enc_grants (path : FrToBytes.RISCV64.Nested.Native env.schedule tick m u events last out) :
    Grants base s u out := by
  intro q within grant
  induction path with
  | nil => exact grant
  | @cons t _ _ _ before _ op _ _ _ _ _ _ ih =>
    apply ih
    have eq := q.permitted_agrees before.mem (env.schedule.advance t before) _ (env.schedule.preserves t before) within
    exact Crypto.AES128CTR.RISCV64.Op.permitted_after (.core op) (before.write (env.schedule.advance t before)) q (eq ▸ grant)

theorem Encoding.Run.write (p : Issued base s u i) : Encoded base s out i := by
  have h := p.payload.stable
  have keep (q : Addr) (held : (scope base s).protected q)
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
  have saved : ∀ q, (saves s).Contains q → out.mem.cells q = (framed 0 s).mem.cells q := by
    intro q hit
    have f := c.saves_inside q hit
    exact (run.preserve a q (.inr (.inl f)) (a.h.stack_away c q hit)
      (fun dst => c.stackOutput _ ⟨f,dst⟩)).trans (h.saved _ hit)
  have preserve := run.result.saved
  have fixed := run.result.fixed
  refine ⟨⟨⟨run.result.stack.trans h.stack,(fixed 3#5 (by decide)).trans h.gp,
    (fixed 4#5 (by decide)).trans h.tp,saved,?_,?_⟩,roots,data,written⟩,
    ⟨(preserve 2).trans p.cursor.src,(preserve 4).trans p.cursor.dst,(preserve 5).trans p.cursor.left⟩,
    run.result.pc.trans a.h.link,run.result.returnStatus⟩
  · intro q l
    exact (keep _ (.inl l) (fun st => c.stackFixed _ st l) (fun dst => c.outputFixed _ dst l)).trans (h.fixed _ l)
  · exact fun i hi ok => enc_grants (env := env) run.path i hi (h.grants _ hi ok)

end Crypto.Kzg.ExtendedCells.RISCV64
