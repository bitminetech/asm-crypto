import Proofs.KzgExtendedCells.X86ReversalRun
import Proofs.KzgDomain.Qualified.ARMValue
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

open Crypto.Kzg.Domain.Qualified.ARM64 (permutation_pointwise)
open Crypto.KzgBitReversal (entries address reversed)
open Crypto.Kzg.Fft (Represents cells Reversed)
open Crypto.Kzg.RootsOfUnity (Prefix)
open Crypto.X86_64 (Event)
open Crypto.KzgBitReversal.X86_64 (callScope)

structure Transformed (profile : Profile) (base : Val) (s u : Cpu) : Prop where
  stable : Stable profile base s u
  copies : Copies s u
  pc : u.rip = base + 117#64
  roots : Prefix (byteView u.mem) (table s).base 8192 8192
  data : Represents (cells (poly s) (byteView u.mem)) (extended (source s))
  stack : u.regs.get .rsp = s.regs.get .rsp - 56#64

theorem Turn.transformed {profile : Profile} {base : Val} {s u out : Cpu} {tick : Nat}
    (c : Invocation profile base s) (h : Turn profile base s u)
    {env : Environment c} {es : List Event}
    (bit : ReversalRun c (h.ready c) env tick es out) :
    Transformed profile base s out := by
  have data : Represents (cells (poly s) (byteView out.mem)) (extended (source s)) := by
    apply h.permutation
    funext i j
    have actual := permutation_pointwise bit.result.values i j
    change out.mem.read (address (u.regs.get .rdi) i j) =
      u.mem.read (address (u.regs.get .rdi) (reversed 13 i) j) at actual
    rw [h.dest] at actual
    exact actual
  have keep := bit.result.abi.saved
  have plat : abiPlatform out = abiPlatform u :=
    congrArg (fun p => (p.1,p.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2)) bit.result.platform
  have away (p : Val) (no : ¬(frame s).Contains p) (np : ¬(poly s).Contains p) :
      ¬(callScope (reversalBase profile base) 13 32 u).exclusive p := by
    rintro (dest | scratch)
    · exact np (reversal_array (h.ready c) ▸ dest)
    · rw [reversal_scratch_area (h.ready c)] at scratch
      exact no (regionSlice_inside _ 272 56 c.frame_valid (by change 272+56 ≤ 392; decide) p scratch)
  refine ⟨⟨bit.result.abi.live,plat.trans h.stable.platform,?_,?_⟩,
    ⟨(keep 0).trans h.copies.vals,(keep 1).trans h.copies.roots,(keep 2).trans h.copies.dst⟩,
    bit.result.abi.link.trans h.link,?_,data,?_⟩
  · intro p hit
    have f := c.outer_saves_inside p hit
    refine (bit.keeps p (.inr (.inl f)) ?_).trans (h.stable.saved p hit)
    rintro (dest | scratch)
    · exact c.stackPoly p ⟨f,reversal_array (h.ready c) ▸ dest⟩
    · rw [reversal_scratch_area (h.ready c)] at scratch
      exact regionSlices_disjoint (frame s) 272 56 344 48 c.frame_valid (by decide)
        (by change 344 + 48 ≤ 392; decide) p ⟨scratch,hit⟩
  · intro r l p hit
    exact (bit.keeps _ (.inl ⟨_,l,hit⟩) (away _ (fun f => c.frameFixed _ l _ ⟨f,hit⟩)
      (fun a => c.polyFixed _ l _ ⟨a,hit⟩))).trans (h.stable.fixed _ l _ hit)
  · apply prefix_cells c.tableValid h.roots
    exact fun p a => same_cell_of_read (bit.keeps p (.inr (.inr (.inl a)))
      (away _ (fun f => c.frameTable _ ⟨f,a⟩) (fun b => c.tablePoly _ ⟨a,b⟩)))
  · apply bit.result.abi.stack.trans
    change u.regs.get .rsp + 8#64 = _
    rw [h.stack,childStack,show (64#64 : Val) = 56#64 + 8#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]

end Crypto.Kzg.ExtendedCells.X86_64
