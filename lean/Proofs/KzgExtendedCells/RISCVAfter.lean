import Proofs.KzgExtendedCells.RISCVReversalRun
import Proofs.KzgDomain.Qualified.ARMValue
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

open Crypto.Kzg.Domain.Qualified.ARM64 (permutation_pointwise)
open Crypto.KzgBitReversal (entries address reversed)
open Crypto.Kzg.Fft (Represents cells Reversed)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.RISCV64.SailPort

structure Transformed (base : Addr) (s u : CPU) : Prop where
  stable : Stable base s u
  copies : Copies s u
  pc : u.pc = base + 122#64
  roots : Prefix u.mem (table s).base 8192 8192
  data : Represents (cells (poly s) u.mem) (extended (source s))

theorem Turn.transformed {base : Addr} {s u out : CPU} {tick : Nat}
    (c : Invocation base s) (h : Turn base s u)
    {env : Environment base s} {m n : Machine} {es : List (List Access)}
    (bit : ReversalRun c env tick m h es n out) :
    Transformed base s out := by
  have data : Represents (cells (poly s) out.mem) (extended (source s)) := by
    apply h.permutation
    funext i j
    have actual := permutation_pointwise bit.result.values i j
    change out.mem.read8 (address (u.reg 10#5) i j) =
      u.mem.read8 (address (u.reg 10#5) (reversed 13 i) j) at actual
    rw [h.dest] at actual
    exact actual
  have keep := bit.result.saved
  refine ⟨⟨(keep 2#5 (by decide)).trans h.stable.stack,(keep 3#5 (by decide)).trans h.stable.gp,
    (keep 4#5 (by decide)).trans h.stable.tp,?_,?_,?_⟩,
    ⟨(keep 9#5 (by decide)).trans h.copies.vals,(keep 18#5 (by decide)).trans h.copies.roots,
    (keep 19#5 (by decide)).trans h.copies.dst⟩,bit.result.returns.trans h.link,?_,data⟩
  · intro p hit
    have f := c.saves_inside p hit
    exact (bit.kept _ (.inr (.inl f)) (fun a => c.stackPoly _ ⟨f,a⟩)).trans (h.stable.saved _ hit)
  · intro p hit
    exact (bit.kept _ (.inl hit) (fun a => c.polyFixed _ a hit)).trans (h.stable.fixed _ hit)
  · exact fun a g ok => bit.permission _ g (h.stable.grants _ g ok)
  · apply prefix_cells c.tableValid h.roots
    exact fun p a => bit.kept p (.inr (.inr (.inl a))) (fun b => c.tablePoly _ ⟨a,b⟩)

end Crypto.Kzg.ExtendedCells.RISCV64
