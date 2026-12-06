import Proofs.Ed25519ScalarReduce.X86LowerGeometry

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.X86_64 (readLimbs)

local notation "MulScope" => ScalarMul.X86_64.callScope
local notation "MulInvoke" => ScalarMul.X86_64.Invocation

theorem Invocation.lower_unchanged {base : Val} (call : Invocation base) (p : Val)
    (outside : ¬ (scratchRegion call.cpu).Contains p) :
    (lowerEntry base call.cpu).mem.read p = call.cpu.mem.read p := by
  let s := beforeFirst call.cpu
  let done := lowerEntry base call.cpu
  have valid : (ScalarMul.X86_64.linkRegion done).Valid := by
    rw [call.lower_geometry.link]
    exact regionSlice_valid _ _ _ call.scratch.extent (by change _ ≤ 240; decide)
  have disj : ¬ (ScalarMul.X86_64.linkRegion done).Contains p := by
    rw [call.lower_geometry.link]
    exact fun h => outside (regionSlice_inside _ _ _ call.scratch.extent (by change _ ≤ 240; decide) p h)
  have offset := caller_outside_delta _ valid p disj
  let site := Site.lowerProduct
  have word : (ScalarMul.X86_64.linkRegion done).base = s.regs.get .rsp - 8#64 := (site.call_state base s).1
  rw [word] at offset
  change done.mem.read p = _
  rw [(site.call_state base s).2.2.1]
  exact (store64_outside s.mem _ _ p offset).trans (call.before_first_outside p outside)

theorem Invocation.lower_code {base : Val} (call : Invocation base) (text : Text) :
    Crypto.X86_64.FieldReplay.loaded text.bytes (text.address base) (lowerEntry base call.cpu) := by
  intro i inside
  have inText : (text.region base).Contains (text.address base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset _ (call.codeValid text) i inside
  have same := call.lower_unchanged _ (fun hit => call.scratchCode text _ ⟨hit, inText⟩)
  exact (congrArg UInt8.ofBitVec same).trans (call.code text i inside)

theorem Invocation.lower_return {base : Val} (call : Invocation base) :
    canonical ((lowerEntry base call.cpu).mem.readSize .q ((lowerEntry base call.cpu).regs.get .rsp)) = true := by
  change canonical ((Site.lowerProduct.called base (beforeFirst call.cpu)).mem.readSize .q
    ((Site.lowerProduct.called base (beforeFirst call.cpu)).regs.get .rsp)) = true
  rw [Site.lowerProduct.resume_word base (beforeFirst call.cpu), call.first_arguments.1]
  have inside : (Text.entry.region base).Contains (base + BitVec.ofNat 64 117) :=
    caller_region_contains_offset _ (call.codeValid .entry) 117 (by change 117 < Crypto.Keccak256.byteLength image; decide +kernel)
  have addr : base + 112#64 + 5#64 = base + BitVec.ofNat 64 117 := by bv_omega
  exact (congrArg canonical addr).trans (call.codeAccess .entry _ inside).1

private theorem restrict_readable {region scopeRegion : Region} {a : Authority} {scope : BorrowScope}
    (valid : region.Valid) (always : ScalarMul.X86_64.Readable scopeRegion a)
    (within : ∀ p, region.Contains p → scopeRegion.Contains p)
    (allows : ∀ p, region.Contains p → scope.protected p) :
    ScalarMul.X86_64.Readable region (childAuthority a scope) := by
  refine ⟨valid, ?_⟩
  intro p hit
  obtain ⟨canon, readable⟩ := always.read p (within p hit)
  exact ⟨canon, readable, allows p hit⟩

private theorem restrict_write {region scopeRegion : Region} {a : Authority} {scope : BorrowScope}
    (always : ∀ p, scopeRegion.Contains p → canonical p = true ∧ a.writable p)
    (within : ∀ p, region.Contains p → scopeRegion.Contains p)
    (allows : ∀ p, region.Contains p → scope.exclusive p) :
    ∀ p, region.Contains p → canonical p = true ∧ (childAuthority a scope).writable p := by
  intro p hit
  obtain ⟨canon, writable⟩ := always p (within p hit)
  exact ⟨canon, writable, allows p hit⟩

def Invocation.internal_product {base : Val} (call : Invocation base) (s : Cpu) {leftOff rightOff resultOff : Nat}
    (geom : ProductGeometry base call.cpu s leftOff rightOff resultOff)
    (leftStart : 48 ≤ leftOff) (order : leftOff + 32 ≤ resultOff)
    (fits : resultOff + 32 ≤ 240) (rightFits : rightOff + 32 ≤ 136)
    (pc : s.rip = Text.multiply.address base) (live : s.ms = none)
    (code : Crypto.X86_64.LocalReplay.loaded Text.multiply.bytes (Text.multiply.address base) s)
    (aligned : (s.regs.get .rsp).toNat % 16 = 8 ∧
      (ScalarMul.X86_64.leftRegion s).base.toNat % 8 = 0 ∧
      (ScalarMul.X86_64.rightRegion s).base.toNat % 8 = 0 ∧
      (ScalarMul.X86_64.resultRegion s).base.toNat % 8 = 0 ∧
      (ScalarMul.X86_64.tableRegion s).base.toNat % 8 = 0)
    (returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (letModulus : Modulus (readLimbs s.mem (poolRegion base).base).value
      (s.mem.readSize .q ((poolRegion base).base + 32#64)).toNat)
    (rightBound : (readLimbs s.mem ((poolRegion base).base + BitVec.ofNat 64 rightOff)).value <
      (readLimbs s.mem (poolRegion base).base).value) :
    MulInvoke (Text.multiply.address base) := by
  let dest := Text.multiply.address base
  let scope := MulScope dest s
  have leftFits : leftOff + 32 ≤ 240 := by omega
  have stackResult : 56 ≤ resultOff := by omega
  have stackContains (off len : Nat) (fits : off + len ≤ 240) (p : Val)
      (inside : (regionSlice (scratchRegion call.cpu) off len).Contains p) : (scratchRegion call.cpu).Contains p :=
    regionSlice_inside _ _ _ call.scratch.extent fits p inside
  have poolContains (p : Val) (inside : (ScalarMul.X86_64.rightRegion s).Contains p) :
      (poolRegion base).Contains p := by
    rw [geom.right] at inside
    exact regionSlice_inside _ _ _ call.pool.extent rightFits p inside
  refine { cpu := s
           authority := childAuthority call.authority scope
           pc := pc
           live := live
           code := code
           stackAligned := aligned.1
           leftAligned := aligned.2.1
           rightAligned := aligned.2.2.1
           resultAligned := aligned.2.2.2.1
           tableAligned := aligned.2.2.2.2
           codeExtent := call.codeValid .multiply
           codeAccess := ?_
           executableReadOnly := fun p h w => call.codeReadOnly p h.1 w.1
           left := ?_
           right := ?_
           table := ?_
           stackExtent := ?_
           stackResult := ?_
           scratch := ?_
           scratchWrite := ?_
           scratchLeft := ?_
           scratchRight := ?_
           scratchTable := ?_
           link := ?_
           resultLeft := ?_
           resultRight := ?_
           resultTable := ?_
           resultExtent := ?_
           resultWrite := ?_
           permissions := child_scoped _ _
           returnCanonical := returnCanonical
           modulus := ?_
           rightBound := ?_ }
  · intro p hit
    obtain ⟨canon, executeInParent⟩ := call.codeAccess .multiply p hit
    exact ⟨canon, executeInParent, .inl (.inl hit)⟩
  · refine restrict_readable ?_ call.scratch ?_ (fun _ hit => .inl (.inr (.inr (.inl hit))))
    · rw [geom.left]; exact regionSlice_valid _ _ _ call.scratch.extent leftFits
    · rw [geom.left]; exact stackContains leftOff 32 leftFits
  · refine restrict_readable ?_ call.pool poolContains (fun _ hit => .inl (.inr (.inr (.inr (.inl hit)))))
    rw [geom.right]; exact regionSlice_valid _ _ _ call.pool.extent rightFits
  · have location : ScalarMul.X86_64.tableRegion s = poolRegion base := geom.table
    refine restrict_readable (location ▸ call.pool.extent) call.pool ?_
      (fun _ hit => .inl (.inr (.inr (.inr (.inr hit)))))
    intro p hit
    rw [location] at hit
    exact hit
  · rw [geom.stack]; exact regionSlice_valid _ _ _ call.scratch.extent (by change _ ≤ 240; decide)
  · rw [geom.stack, geom.result]; exact regionSlices_disjoint _ 0 56 resultOff 32 call.scratch.extent stackResult fits
  · refine restrict_readable ?_ call.scratch ?_ (fun _ hit => .inr (.inr hit))
    · rw [geom.scratch]; exact regionSlice_valid _ _ _ call.scratch.extent (by change _ ≤ 240; decide)
    · rw [geom.scratch]; exact stackContains 0 48 (by decide)
  · refine restrict_write call.scratchWrite ?_ (fun _ hit => .inr hit)
    rw [geom.scratch]; exact stackContains 0 48 (by decide)
  · rw [geom.scratch, geom.left]; exact regionSlices_disjoint _ 0 48 leftOff 32 call.scratch.extent leftStart leftFits
  · rw [geom.scratch]
    exact disjoint_subsets call.scratchPool (stackContains 0 48 (by decide)) poolContains
  · rw [geom.scratch, geom.table]
    exact disjoint_subsets call.scratchPool (stackContains 0 48 (by decide)) (fun _ h => h)
  · refine restrict_readable ?_ call.scratch ?_ (fun _ hit => .inl (.inr (.inl hit)))
    · rw [geom.link]; exact regionSlice_valid _ _ _ call.scratch.extent (by change _ ≤ 240; decide)
    · rw [geom.link]; exact stackContains 48 8 (by decide)
  · rw [geom.result, geom.left]
    exact fun p hits => regionSlices_disjoint _ leftOff 32 resultOff 32 call.scratch.extent order fits p ⟨hits.2, hits.1⟩
  · rw [geom.result]
    exact disjoint_subsets call.scratchPool (stackContains resultOff 32 fits) poolContains
  · rw [geom.result, geom.table]
    exact disjoint_subsets call.scratchPool (stackContains resultOff 32 fits) (fun _ h => h)
  · rw [geom.result]; exact regionSlice_valid _ _ _ call.scratch.extent fits
  · refine restrict_write call.scratchWrite ?_ (fun _ hit => .inl hit)
    rw [geom.result]; exact stackContains resultOff 32 fits
  · rw [geom.table]; exact letModulus
  · rw [geom.table, geom.right]; exact rightBound

def Invocation.lower_child {base : Val} (call : Invocation base)
    (letModulus : Modulus (readLimbs (lowerEntry base call.cpu).mem (poolRegion base).base).value
      ((lowerEntry base call.cpu).mem.readSize .q ((poolRegion base).base + 32#64)).toNat)
    (rightBound : (readLimbs (lowerEntry base call.cpu).mem ((poolRegion base).base + 72#64)).value <
      (readLimbs (lowerEntry base call.cpu).mem (poolRegion base).base).value) :
    MulInvoke (Text.multiply.address base) :=
  call.internal_product (lowerEntry base call.cpu) call.lower_geometry (by decide) (by decide) (by decide) (by decide)
    rfl ((Site.lowerProduct.call_state base (beforeFirst call.cpu)).2.2.2.2.trans
      call.first_arguments.2.2.2.2.2.2.2.2.2)
    (call.lower_code .multiply) call.lower_alignment call.lower_return letModulus rightBound

end Crypto.Ed25519.ScalarReduce.X86_64
