import Proofs.KzgFrPow.X86ProductInputs

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset write64_cells_outside)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.Kzg.FrMul.X86_64 (NativeResult scratchRegion resultRegion pushed_byte)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

attribute [local irreducible] ProductSite.callee ProductSite.result

theorem RoundProductReady.product_frame {site : ProductSite} {base : Val} {auth : Authority} {s : Cpu}
    (ready : RoundProductReady site base auth s) (span : (roundStack s).Valid) (p : Val)
    (notScratch : ¬(productScratch s).Contains p) (notLink : ¬(callLink s).Contains p)
    (notOutput : ¬(localOutput site s).Contains p) :
    (byteView (site.result s).mem).cells p = (byteView s.mem).cells p := by
  have entry := site.enter ready.pc ready.alive ready.target
  have areas := site.regions entry
  have native := ready.retire_registers.1
  have output := caller_outside_delta _ ready.productAreas.output p (areas.out.symm ▸ notOutput)
  have before := caller_outside_delta _ ready.productAreas.scratch p (areas.scratch.symm ▸ notScratch)
  have link : (callLink s).Valid := by rw [local_link]; exact Crypto.HMACSHA256.regionSlice_valid _ _ _ span (by change 48 ≤ 144; decide)
  have call := caller_outside_delta _ link p notLink
  rw [native.memory]
  refine (writeWords_outside _ _ _ 4 p output).trans ((pushed_byte _ _ before).trans ?_)
  rw [site.callee_memory ready.pc ready.alive ready.target, byteView_write64]
  exact write64_cells_outside _ _ _ _ call

theorem RoundProductReady.frame_outside {site : ProductSite} {base : Val} {auth : Authority} {s : Cpu}
    (ready : RoundProductReady site base auth s) (span : (roundStack s).Valid) (p : Val)
    (outside : ¬(roundStack s).Contains p) :
    (byteView (site.result s).mem).cells p = (byteView s.mem).cells p := by
  refine ready.product_frame span p (fun h => outside ?_) (fun h => outside ?_) (fun h => outside ?_)
  · exact regionSlice_inside _ 0 40 span (by change 40 ≤ 144; decide) p h
  · exact regionSlice_inside _ 40 8 span (by change 48 ≤ 144; decide) p (local_link s ▸ h)
  · cases site
    · exact regionSlice_inside _ 112 32 span (by change 144 ≤ 144; decide) p h
    · exact regionSlice_inside _ 48 32 span (by change 80 ≤ 144; decide) p h

theorem RoundProductReady.copy_held {site : ProductSite} {base : Val} {auth : Authority} {s : Cpu}
    (ready : RoundProductReady site base auth s) (shape : RoundMemory base auth s) :
    readLimbs (site.result s).mem (copyAddress (site.result s)) = readLimbs s.mem (copyAddress s) := by
  have separatedScratch : (productScratch s).Disjoint (localCopy s) :=
    regionSlices_disjoint _ 0 40 80 32 shape.span (by decide) (by change 112 ≤ 144; decide)
  have separatedLink : (callLink s).Disjoint (localCopy s) := shape.call_separate_right .multiply
  have separatedOutput : (localOutput site s).Disjoint (localCopy s) := by
    cases site
    · intro p h
      exact regionSlices_disjoint _ 80 32 112 32 shape.span (by decide) (by change 144 ≤ 144; decide) p ⟨h.2, h.1⟩
    · exact regionSlices_disjoint _ 48 32 80 32 shape.span (by decide) (by change 112 ≤ 144; decide)
  have read (off : Nat) (fits : off + 8 ≤ 32) :
      (byteView (site.result s).mem).read64 ((localCopy s).base + BitVec.ofNat 64 off) =
      (byteView s.mem).read64 ((localCopy s).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inCopy := caller_region_contains_offset (localCopy s) shape.copy_extent (off + j.val)
      (by change off + j.val < 32; have := j.isLt; omega)
    exact ready.product_frame shape.span _ (fun h => separatedScratch _ ⟨h, inCopy⟩)
      (fun h => separatedLink _ ⟨h, inCopy⟩) (fun h => separatedOutput _ ⟨h, inCopy⟩)
  have equalAddr : copyAddress (site.result s) = (localCopy s).base :=
    (congrArg (· + 32#64) ready.retire_registers.2.stack).trans (local_copy_address s).symm
  rw [equalAddr, ← local_copy_address]
  have low : (byteView (site.result s).mem).read64 (localCopy s).base = (byteView s.mem).read64 (localCopy s).base := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using read 0 (by decide)
  simp only [readLimbs, low, read 8 (by decide), read 16 (by decide), read 24 (by decide)]

end Crypto.Kzg.FrPow.X86_64
