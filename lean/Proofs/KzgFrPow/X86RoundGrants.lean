import Proofs.KzgFrPow.X86RoundRegions

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.FrMul.X86_64 (leftRegion rightRegion resultRegion scratchRegion stackRegion poolRegion savedBase CallGrants linkRegion DataPermitted)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants loaded localAccesses)

theorem region_data (authority : Authority) (r : Region) (valid : r.Valid) (write : Bool)
    (grant : ∀ p, r.Contains p → canonical p = true ∧ (if write then authority.writable p else authority.readable p))
    (off width : Nat) (space : off + width ≤ r.bytes) :
    DataPermitted authority ⟨write, r.base + BitVec.ofNat 64 off, width⟩ := by
  rintro _ ⟨j, inside, rfl⟩
  change j < width at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant _ (caller_region_contains_offset _ valid _ (by omega))

theorem RoundMemory.acc_extent {base : Val} {a : Authority} {s : Cpu} (h : RoundMemory base a s) :
    (localAccumulator s).Valid := regionSlice_valid _ 48 32 h.span (by change 80 ≤ 144; decide)

theorem RoundMemory.copy_extent {base : Val} {a : Authority} {s : Cpu} (h : RoundMemory base a s) :
    (localCopy s).Valid := regionSlice_valid _ 80 32 h.span (by change 112 ≤ 144; decide)

theorem RoundMemory.call_extent {base : Val} {a : Authority} {s : Cpu} (h : RoundMemory base a s) :
    (callLink s).Valid := by
  rw [local_link]
  exact regionSlice_valid _ 40 8 h.span (by change 48 ≤ 144; decide)

theorem RoundMemory.call_separate_left {base : Val} {a : Authority} {s : Cpu} (h : RoundMemory base a s) :
    (callLink s).Disjoint (localAccumulator s) := by
  rw [local_link]
  exact regionSlices_disjoint _ _ _ _ _ h.span (by decide) (by change 80 ≤ 144; decide)

theorem RoundMemory.call_separate_right {base : Val} {a : Authority} {s : Cpu} (h : RoundMemory base a s) (site : ProductSite) :
    (callLink s).Disjoint (localRight site s) := by
  cases site
  · exact h.call_separate_left
  · change (callLink s).Disjoint (localCopy s)
    rw [local_link]
    exact regionSlices_disjoint _ _ _ _ _ h.span (by decide) (by change 112 ≤ 144; decide)

theorem RoundMemory.temp_extent {base : Val} {a : Authority} {s : Cpu} (h : RoundMemory base a s) :
    (localTemporary s).Valid := regionSlice_valid _ 112 32 h.span (by change _ ≤ 144; decide)

theorem RoundMemory.call_separate_input {base : Val} {a : Authority} {s : Cpu}
    (h : RoundMemory base a s) (site : ProductSite) : (callLink s).Disjoint (localLeft site s) := by
  cases site
  · exact h.call_separate_left
  · change (callLink s).Disjoint (localTemporary s)
    rw [local_link]
    exact regionSlices_disjoint _ _ _ _ _ h.span (by decide) (by change _ ≤ 144; decide)

theorem RoundMemory.product_areas {base : Val} {a : Authority} {s : Cpu}
    (h : RoundMemory base a s) (site : ProductSite) (areas : ProductRegions site base s) :
    ProductAreas (site.callee s) ∧ (stackRegion (site.callee s)).Valid ∧
      (stackRegion (site.callee s)).Disjoint (resultRegion (site.callee s)) := by
  have left : (localLeft site s).Valid := by cases site <;> first | exact h.acc_extent | exact h.temp_extent
  have right : (localRight site s).Valid := by cases site <;> first | exact h.acc_extent | exact h.copy_extent
  have out : (localOutput site s).Valid := by cases site <;> first | exact h.temp_extent | exact h.acc_extent
  have scratch : (productScratch s).Valid := regionSlice_valid _ 0 40 h.span (by change _ ≤ 144; decide)
  have stack : (productStack s).Valid := regionSlice_valid _ 0 48 h.span (by change _ ≤ 144; decide)
  refine ⟨⟨areas.scratch.symm ▸ scratch, areas.left.symm ▸ left, areas.right.symm ▸ right,
    areas.out.symm ▸ out, ?_, ?_⟩, areas.stack.symm ▸ stack, ?_⟩
  · rw [areas.scratch, areas.left]
    cases site <;> exact regionSlices_disjoint _ _ _ _ _ h.span (by decide) (by change _ ≤ 144; decide)
  · rw [areas.scratch, areas.right]
    cases site <;> exact regionSlices_disjoint _ _ _ _ _ h.span (by decide) (by change _ ≤ 144; decide)
  · rw [areas.stack, areas.out]
    cases site <;> exact regionSlices_disjoint _ _ _ _ _ h.span (by decide) (by change _ ≤ 144; decide)

theorem RoundMemory.link_grant {base : Val} {a : Authority} {s : Cpu} (h : RoundMemory base a s) (write : Bool) :
    DataPermitted a ⟨write, (callLink s).base, 8⟩ := by
  have within (p : Val) (i : (callLink s).Contains p) : (roundStack s).Contains p :=
    regionSlice_inside _ 40 8 h.span (by change 48 ≤ 144; decide) p (local_link s ▸ i)
  have allow : ∀ p, (callLink s).Contains p → canonical p = true ∧
      (if write then a.writable p else a.readable p) := by
    intro p d
    cases write
    · exact h.scratchRead p (within p d)
    · exact h.scratchWrite p (within p d)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    region_data a (callLink s) h.call_extent write allow 0 8 (by change 8 ≤ 8; decide)

theorem RoundMemory.product_grants {base : Val} {a : Authority} {s : Cpu}
    (h : RoundMemory base a s) (site : ProductSite) (enter : ProductEntry site base s) :
    CallGrants a (productBase base) (site.callee s) := by
  let u := site.callee s
  have areas := site.regions enter
  have span := (h.product_areas site areas).1
  have insideAcc (p : Val) (hit : (localAccumulator s).Contains p) :=
    regionSlice_inside _ 48 32 h.span (by change 80 ≤ 144; decide) p hit
  have insideTemp (p : Val) (hit : (localTemporary s).Contains p) :=
    regionSlice_inside _ 112 32 h.span (by change _ ≤ 144; decide) p hit
  have insideLeft (p : Val) (hit : (localLeft site s).Contains p) : (roundStack s).Contains p := by
    cases site
    · exact insideAcc p hit
    · exact insideTemp p hit
  have insideOutput (p : Val) (hit : (localOutput site s).Contains p) : (roundStack s).Contains p := by
    cases site
    · exact insideTemp p hit
    · exact insideAcc p hit
  have insideRight (p : Val) (hit : (localRight site s).Contains p) : (roundStack s).Contains p := by
    cases site
    · exact insideAcc p hit
    · exact regionSlice_inside _ 80 32 h.span (by change 112 ≤ 144; decide) p hit
  have insideScratch (p : Val) (hit : (productScratch s).Contains p) :=
    regionSlice_inside _ 0 40 h.span (by change 40 ≤ 144; decide) p hit
  have rights : (localRight site s).Valid := areas.right ▸ span.right
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off width fits
    change DataPermitted a ⟨false, (leftRegion u).base + BitVec.ofNat 64 off, width⟩
    rw [areas.left]
    exact region_data a _ (areas.left ▸ span.left) false (fun p hit => h.scratchRead p (insideLeft p hit)) off width (by cases site <;> exact fits)
  · intro off width fits
    change DataPermitted a ⟨false, (rightRegion u).base + BitVec.ofNat 64 off, width⟩
    rw [areas.right]
    have size : (localRight site s).bytes = 32 := by cases site <;> rfl
    exact region_data a _ rights false (fun p hit => h.scratchRead p (insideRight p hit)) off width (size.symm ▸ fits)
  · intro off width fits
    change DataPermitted a ⟨true, (resultRegion u).base + BitVec.ofNat 64 off, width⟩
    rw [areas.out]
    exact region_data a _ (areas.out ▸ span.output) true (fun p hit => h.scratchWrite p (insideOutput p hit)) off width (by cases site <;> exact fits)
  · intro off fits
    change DataPermitted a ⟨false, (scratchRegion u).base + BitVec.ofNat 64 off, 8⟩
    rw [areas.scratch]
    exact region_data a _ (areas.scratch ▸ span.scratch) false (fun p hit => h.scratchRead p (insideScratch p hit)) off 8 fits
  · intro off fits
    change DataPermitted a ⟨true, (scratchRegion u).base + BitVec.ofNat 64 off, 8⟩
    rw [areas.scratch]
    exact region_data a _ (areas.scratch ▸ span.scratch) true (fun p hit => h.scratchWrite p (insideScratch p hit)) off 8 fits
  · have ptr : u.regs.get .rsp = (callLink s).base := enter.stack
    rw [ptr]
    exact h.link_grant false
  · intro off width lo hi
    have grant := region_data a (poolRegion (multiplyAddress base)) h.pool false h.poolRead
      (off - Crypto.Kzg.FrMul.x86ModulusOffset) width (by change off - Crypto.Kzg.FrMul.x86ModulusOffset + width ≤ 40; omega)
    simpa only [poolRegion, multiplyAddress, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le lo] using grant

end Crypto.Kzg.FrPow.X86_64
