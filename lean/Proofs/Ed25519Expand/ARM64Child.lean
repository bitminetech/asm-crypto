import Proofs.Ed25519Expand.ARM64Entry

namespace Crypto.Ed25519.Expand.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset read8_of_cell)
open Crypto.Ed25519.PublicKey.ARM64
open Crypto.HMACSHA256 (stackRegion stackRegion_slice stackRegion_aligned regionSlice
  regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (stack_mask read64_eq_of_cells)
open Crypto.Keccak256 (CallMemory machineAuthority)
open Crypto.Reference.SHA512Block (Word roundConstant)
open Crypto.SHA512Blocks.ARM64.Caller

abbrev Invocation.child {base profile} (c : Invocation base profile) := expandSHAEntry profile c.view
abbrev Invocation.childMemory {base profile} (c : Invocation base profile) :=
  callMemory (shaBase profile base) c.child 56

theorem Invocation.childRegions {base profile} (c : Invocation base profile) :
    c.childMemory.input = regionSlice c.memory.frame 1056 56 ∧
    c.childMemory.digest = c.memory.output ∧
    c.childMemory.frame = regionSlice c.memory.frame 0 1056 ∧
    c.childMemory.image = c.memory.sha := by
  have front := c.prefixResult
  constructor
  · change (⟨c.child.readReg64 .x0, 56⟩ : Region) = regionSlice (stackRegion c.view.sp 1216) 1056 56
    rw [front.descriptor, front.stack, stackRegion_slice _ _ _ _ (by decide)]
  constructor
  · change (⟨c.child.readReg64 .x1, 64⟩ : Region) = ⟨c.view.readReg64 .x1, 64⟩
    rw [front.destination]
  constructor
  · change (⟨c.child.sp - 1056#64, 1056⟩ : Region) = regionSlice (stackRegion c.view.sp 1216) 0 1056
    rw [front.stack, BitVec.sub_sub, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  · rfl

theorem Invocation.childReads {base profile} (c : Invocation base profile) :
    (∀ p, c.childMemory.input.Contains p → c.child.mem.canRead p 1 = true) ∧
    (∀ p, c.childMemory.frame.Contains p → c.child.mem.canRead p 1 = true) ∧
    (∀ p, c.childMemory.image.Contains p → c.child.mem.canRead p 1 = true) := by
  obtain ⟨trace, steps⟩ := c.prefixResult.path
  have root(p : Word) (hit : c.memory.frame.Contains p) :=
    steps.keepsReadable p 1 (c.memory.readOne c.layout _ p (.inr (.inl hit)))
  have regions := c.childRegions
  refine ⟨?_, ?_, ?_⟩
  · intro p hit
    exact root p (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide) _ (regions.1 ▸ hit))
  · intro p hit
    exact root p (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide) _ (regions.2.2.1 ▸ hit))
  · intro p hit
    exact steps.keepsReadable p 1 (c.memory.readOne c.layout _ p (.inl (.inr (.inr (regions.2.2.2 ▸ hit)))))

theorem Invocation.childWrites {base profile} (c : Invocation base profile) :
    ∀ p, c.childMemory.scope.exclusive p → c.child.mem.canWrite p 1 = true := by
  obtain ⟨trace, steps⟩ := c.prefixResult.path
  intro p hit
  apply steps.keepsWritable
  apply c.memory.writeOne c.layout
  rcases hit with output | frame
  · exact .inl (c.childRegions.2.1 ▸ output)
  · exact .inr (regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide) _ (c.childRegions.2.2.1 ▸ frame))

private theorem Invocation.childAlignment {base profile} (c : Invocation base profile) :
    c.child.sp.toNat % 16 = 0 ∧ 1056 ≤ c.child.sp.toNat := by
  have stack := c.prefixResult.stack
  rw [stack]
  have endFrame := Crypto.HMACSHA256.frame_base_end c.view.sp 160 (by have h : 1216 ≤ c.view.sp.toNat := c.space; omega)
  exact ⟨stackRegion_aligned c.view.sp 160 c.stackAlign (by decide) (by have h : 1216 ≤ c.view.sp.toNat := c.space; omega), by
    have := c.space
    change 1216 ≤ c.view.sp.toNat at this
    omega⟩

private theorem Invocation.codeAtChild {base profile} (c : Invocation base profile) :
    LinkedImage (shaBase profile base) c.child.mem := by
  let sha := shaBase profile base
  obtain ⟨events, path⟩ := c.prefixResult.path
  have same (off : Nat) (fits : off + 8 ≤ 2352) :
      c.child.mem.read64 (sha + BitVec.ofNat 64 off) = c.view.mem.read64 (sha + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    let p := sha + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val
    have image : c.memory.sha.Contains p := by
      have member := caller_region_contains_offset c.memory.sha c.layout.shaValid (off + i.val) (by change off + i.val < 2352; have := i.isLt; omega)
      simpa only [p, BitVec.ofNat_add, BitVec.add_assoc] using member
    exact path.frame_outside_exclusive (c.memory.scoped c.layout c.cpu.mem) p
      (c.memory.noSharedWrite c.layout p (.inr (.inr image)))
  refine ⟨path.keepsCode c.shaCode.wrapper, path.keepsCode c.shaCode.init,
    path.keepsCode c.shaCode.update, path.keepsCode c.shaCode.final, path.keepsCode c.shaCode.blocks, ?_, ?_, ?_⟩
  · intro i
    have word := same (2280 + 8 * i.val) (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at word
    exact word.trans (c.shaCode.initial i)
  · exact (same 2344 (by decide)).trans c.shaCode.singleBlock
  · intro i
    have word := same (1640 + 8 * i.val) (by have := i.isLt; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at word
    exact word.trans (c.shaCode.constants i)

def Invocation.admittedChild {base profile} (c : Invocation base profile) :
    CallerEntry (shaBase profile base) c.child (seedDescriptor c.seed) 56 (machineAuthority c.child.mem) := by
  have ranges := c.childRegions
  have joined := c.childAlignment
  have reads := c.childReads
  have inputSub (p : Word) (h : c.childMemory.input.Contains p) : c.memory.frame.Contains p :=
    regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide) p (ranges.1 ▸ h)
  have frameSub (p : Word) (h : c.childMemory.frame.Contains p) : c.memory.frame.Contains p :=
    regionSlice_inside _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide) p (ranges.2.2.1 ▸ h)
  have valid : c.childMemory.Valid (seedDescriptor c.seed) (machineAuthority c.child.mem) := by
    refine ⟨?_, by change 56 < 2^64; decide, by change 56 ≤ 56; decide, ranges.1.symm ▸ regionSlice_valid _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide),
      ranges.2.1.symm ▸ c.layout.outputValid, ranges.2.2.1.symm ▸ regionSlice_valid _ _ _ c.layout.frameValid (by change _ ≤ 1216; decide),
      ranges.2.2.2.symm ▸ c.layout.shaValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, reads.1, reads.2.1, reads.2.2,
      fun p h => c.childWrites p (.inr h), fun p h => c.childWrites p (.inl h)⟩
    · simp [seedDescriptor, Crypto.Reference.ByteList.WellFormed, ByteArray.size]
    · change (c.child.readReg64 .x0).toNat % 8 = 0
      rw [c.prefixResult.descriptor]
      have h : (expandSHAEntry profile c.view).sp.toNat % 16 = 0 := joined.1
      omega
    · change (c.child.readReg64 .x1).toNat % 8 = 0
      rw [c.prefixResult.destination]
      exact c.digestAlign
    · exact fun p hit => c.layout.outputFrame p ⟨ranges.2.1 ▸ hit.1, inputSub _ hit.2⟩
    · exact fun p hit => c.layout.outputFrame p ⟨ranges.2.1 ▸ hit.1, frameSub _ hit.2⟩
    · exact fun p hit => c.layout.outputSha p ⟨ranges.2.1 ▸ hit.1, ranges.2.2.2 ▸ hit.2⟩
    · rw [ranges.1, ranges.2.2.1]
      exact regionSlices_disjoint c.memory.frame 0 1056 1056 56 c.layout.frameValid (by decide) (by change 1056 + 56 ≤ 1216; decide)
    · exact fun p hit => c.layout.frameSha p ⟨frameSub _ hit.1, ranges.2.2.2 ▸ hit.2⟩
  refine ⟨valid, actualSeedDescriptor profile c.view c.seed c.header c.payload c.preparedBytes,
    c.codeAtChild, ?_, c.prefixResult.entry, beq_iff_eq.mpr (stack_mask _ joined.1), joined.2, c.prefixResult.running⟩
  intro p _ perm
  change c.child.mem.canExec p 1 = true
  simp [Arm64.Memory.canExec, Arm64.Memory.allPerm, perm, Arm64.Perm.rx]

def Invocation.physicalChild {base profile} (c : Invocation base profile) :
    PhysicalSeedGrants (shaBase profile base) c.child c.seed := by
  let sha := shaBase profile base
  have valid := c.admittedChild.memory
  have reads := c.childReads
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro i fit
    have source := caller_region_contains_offset c.childMemory.image valid.imageValid (1640 + i) (by change 1640 + i < 2352; omega)
    apply reads.2.2
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using source
  · intro p hit _
    exact reads.1 p (hit.elim valid.header_inside valid.payload_inside)
  · intro p hit
    rcases hit with header | payload | frame
    · exact reads.1 p (valid.header_inside header)
    · exact reads.1 p (valid.payload_inside payload)
    · exact reads.2.1 p frame
  · intro p hit
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] using c.childWrites p hit

end Crypto.Ed25519.Expand.ARM64
