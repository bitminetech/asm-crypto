import Proofs.KzgRootsOfUnity.Qualified.X86ProductRegions
import Proofs.KzgRootsOfUnity.Qualified.X86First
import Proofs.KzgRootsOfUnity.Qualified.X86Product

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrMul.X86_64 (stackRegion scratchRegion savedBase leftRegion rightRegion resultRegion linkRegion
  callScope poolRegion codeRegion constantWord correctionConstants)
open Crypto.Kzg.FrSub (modulus)

private theorem element_aligned (p : Val) (h : p.toNat % 8 = 0) (i : Nat) :
    (element p i).base.toNat % 8 = 0 := by
  change (p + BitVec.ofNat 64 (32 * i)).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem product_pool_aligned {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) :
    (poolRegion (multiplyBase base)).base.toNat % 8 = 0 := by
  have offset : (BitVec.ofInt 64 x86MultiplyDelta + BitVec.ofNat 64 Crypto.Kzg.FrMul.x86ModulusOffset).toNat % 8 = 0 :=
    by decide +kernel
  change (base + BitVec.ofInt 64 x86MultiplyDelta + BitVec.ofNat 64 Crypto.Kzg.FrMul.x86ModulusOffset).toNat % 8 = 0
  rw [BitVec.add_assoc, BitVec.toNat_add]
  have h := c.imageAlign
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem product_invocation {base : Val} {s v t : Cpu} {order i : Nat} (c : ScopedInvocation base s order)
    {events : List Event} (path : LinkedReplay base c.authority s events t)
    (args : ProductArgs base v t i) (stack : v.regs.get .rsp = locals s)
    (table : v.regs.get .rbx = s.regs.get .rsi) (positive : 0 < i) (more : i < order)
    (rightBound : (readLimbs t.mem (rightRegion t).base).value < modulus) :
    ∃ inner : Crypto.Kzg.FrMul.X86_64.Invocation (multiplyBase base),
      inner.cpu = t ∧ inner.authority = c.authority := by
  obtain ⟨sp, dest, left, right⟩ := product_region_placement args stack table
  have boundsStack : 160 + 48 ≤ (stackArea s).bytes := by change 160 + 48 ≤ 328; decide
  have boundsScratch : 160 + 40 ≤ (stackArea s).bytes := by change 160 + 40 ≤ 328; decide
  have boundsLink : 200 + 8 ≤ (stackArea s).bytes := by change 200 + 8 ≤ 328; decide
  have boundsRight : 240 + 32 ≤ (stackArea s).bytes := by change 240 + 32 ≤ 328; decide
  have workIn : ∀ p, (stackRegion t).Contains p → (stackArea s).Contains p := by
    rw [product_stack sp]
    exact regionSlice_inside _ _ _ c.stackValid boundsStack
  have scratchIn : ∀ p, (scratchRegion t).Contains p → (stackArea s).Contains p := by
    rw [product_scratch sp]
    exact regionSlice_inside _ _ _ c.stackValid boundsScratch
  have outIn : ∀ p, (resultRegion t).Contains p → (tableArea s order).Contains p := by
    rw [dest]; exact fun p hit => element_contains c.tableValid more hit
  have predLt : i - 1 < order := by omega
  have leftIn : ∀ p, (leftRegion t).Contains p → (tableArea s order).Contains p := by
    rw [left]; exact fun p hit => element_contains c.tableValid predLt hit
  have rightIn : ∀ p, (rightRegion t).Contains p → (stackArea s).Contains p := by
    rw [right]
    exact regionSlice_inside _ _ _ c.stackValid boundsRight
  have linkIn : ∀ p, (linkRegion t).Contains p → (stackArea s).Contains p := by
    rw [product_link sp]
    exact regionSlice_inside _ _ _ c.stackValid boundsLink
  have poolPresent : poolRegion (multiplyBase base) ∈ fixedRegions base s := by simp [fixedRegions]
  have codePresent : codeRegion (multiplyBase base) ∈ fixedRegions base s := by simp [fixedRegions]
  have fixedWord (off : Nat) (fits : off + 8 ≤ 40) :
      constantWord t (multiplyBase base) off = constantWord s (multiplyBase base) off := by
    have same := c.fixed_word path poolPresent off fits
    simpa only [constantWord, poolRegion, BitVec.ofNat_add, BitVec.add_assoc] using same
  have constants : correctionConstants t (multiplyBase base) = correctionConstants s (multiplyBase base) := by
    simp only [correctionConstants, fixedWord 0 (by decide), fixedWord 8 (by decide),
      fixedWord 16 (by decide), fixedWord 24 (by decide)]
  have ro (p : Val) (h : c.authority.executable p) (w : c.authority.writable p) : False :=
    c.multiplyCode.separate p h w
  have codeExtent := c.fixedValid _ codePresent
  refine ⟨{
    cpu := t, authority := c.authority, pc := args.pc, live := args.live
    code := path.keeps_code c.multiplyCode c.multiplyImage
    stackAligned := sp.symm ▸ child_stack_aligned c.toInvocation
    leftAligned := left.symm ▸ element_aligned _ c.tableAlign _
    rightAligned := ?_
    resultAligned := dest.symm ▸ element_aligned _ c.tableAlign _
    poolAligned := product_pool_aligned c.toInvocation
    codeExtent := codeExtent
    codeAccess := ?_
    executableReadOnly := ro
    left := ⟨left.symm ▸ element_valid c.tableValid predLt, ?_⟩
    right := ⟨right.symm ▸ regionSlice_valid _ _ _ c.stackValid boundsRight, ?_⟩
    pool := ⟨c.fixedValid _ poolPresent, ?_⟩
    stackExtent := (product_stack sp).symm ▸ regionSlice_valid _ _ _ c.stackValid boundsStack
    stackResult := fun p h => c.stackTable p ⟨workIn p h.1, outIn p h.2⟩
    scratch := ⟨(product_scratch sp).symm ▸ regionSlice_valid _ _ _ c.stackValid boundsScratch, ?_⟩
    scratchWrite := ?_
    scratchLeft := fun p h => c.stackTable p ⟨scratchIn p h.1, leftIn p h.2⟩
    scratchRight := ?_
    scratchPool := fun p h => c.stackFixed _ poolPresent p ⟨scratchIn p h.1, h.2⟩
    link := ⟨(product_link sp).symm ▸ regionSlice_valid _ _ _ c.stackValid boundsLink, ?_⟩
    resultExtent := dest.symm ▸ element_valid c.tableValid more
    resultWrite := ?_
    resultDisjoint := ?_
    returnCanonical := ?_
    modulusImage := constants.symm ▸ c.modulusBytes
    inverseImage := (fixedWord 32 (by decide)).symm ▸ c.inverse
    rightBound := rightBound
  }, rfl, rfl⟩
  · have place := congrArg Region.base ((point_slice s).trans right.symm)
    exact place ▸ point_aligned c.toInvocation
  · intro p h
    let i := (p - multiplyBase base).toNat
    have iNat : i = p.toNat - (multiplyBase base).toNat := BitVec.toNat_sub_of_le h.1
    have inside : i < Crypto.Keccak256.byteLength Crypto.Kzg.FrMul.x86Instructions := by
      change (multiplyBase base).toNat ≤ p.toNat ∧
        p.toNat < (multiplyBase base).toNat + Crypto.Keccak256.byteLength Crypto.Kzg.FrMul.x86Instructions at h
      omega
    have atP := Crypto.ARM64.Imported.address_reconstruct (multiplyBase base) p
    have given := c.multiplyCode.code i inside
    rw [atP] at given
    exact given
  · exact fun p h => c.readable p (.inr (.inr (leftIn p h)))
  · exact fun p h => c.readable p (.inr (.inl (rightIn p h)))
  · intro p h
    have given := c.fixed_read poolPresent p h
    exact given
  · intro p h
    have given := c.readable p (.inr (.inl (scratchIn p h)))
    exact given
  · intro p h
    have given := c.writable p (.inl (scratchIn p h))
    exact given
  · rw [product_scratch sp, right]
    exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by decide) boundsRight
  · intro p h
    have given := c.readable p (.inr (.inl (linkIn p h)))
    exact given
  · intro p h
    have given := c.writable p (.inr (outIn p h))
    exact given
  · intro p owns shared
    rcases shared with code | pool | link | lhs | rhs
    · exact c.tableFixed _ codePresent p ⟨outIn p owns, code⟩
    · exact c.tableFixed _ poolPresent p ⟨outIn p owns, pool⟩
    · exact c.stackTable p ⟨linkIn p link, outIn p owns⟩
    · have different : i - 1 < i := by omega
      rw [dest] at owns
      rw [left] at lhs
      exact elements_disjoint c.tableValid different more p ⟨lhs, owns⟩
    · exact c.stackTable p ⟨rightIn p rhs, outIn p owns⟩
  · rw [args.link]
    exact ((c.code .roots).code 0xc1 (by decide +kernel)).1

end Crypto.Kzg.RootsOfUnity.Qualified.X86_64
