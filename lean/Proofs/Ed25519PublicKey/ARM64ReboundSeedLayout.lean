import Proofs.Ed25519PublicKey.ARM64ReboundSeedFetched

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Baseline (Authority Region)
open Crypto.SHA512Blocks.ARM64.Caller
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets
  stackRegion stackRegion_slice stackRegion_valid)
open Crypto.Keccak256 (CallMemory)

private theorem seedLayout (seed : Vector UInt8 32) : (seedDescriptor seed).WellFormed := by
  have count : (seedDescriptor seed).bytes.size = 32 := by
    unfold seedDescriptor ByteArray.size
    exact Vector.size_toArray _
  unfold Crypto.Reference.ByteList.WellFormed
  rw [count]
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 56 ∧ 32 ≤ 56 - 24
  decide

structure ExpandSeedLayout (root base : Word) (s : Arm64.State) : Prop where
  stack : s.sp = root - 448#64
  descriptor : s.readReg64 .x0 = s.sp
  destination : s.readReg64 .x1 = root - 288#64
  stackSpace : 1504 ≤ root.toNat
  stackAligned : s.spAligned = true
  destAligned : (root - 288#64).toNat % 8 = 0
  imageValid : (callMemory base s 56).image.Valid
  separate : (stackRegion root 1504).Disjoint (callMemory base s 56).image

theorem ExpandSeedLayout.inputRegion {root base s} (layout : ExpandSeedLayout root base s) :
    (callMemory base s 56).input = regionSlice (stackRegion root 1504) 1056 56 := by
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.readReg64 .x0, 56⟩ : Region) = _
  rw [layout.descriptor, layout.stack]

theorem ExpandSeedLayout.outputRegion {root base s} (layout : ExpandSeedLayout root base s) :
    (callMemory base s 56).digest = regionSlice (stackRegion root 1504) 1216 64 := by
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.readReg64 .x1, 64⟩ : Region) = _
  rw [layout.destination]

theorem ExpandSeedLayout.frameRegion {root base s} (layout : ExpandSeedLayout root base s) :
    (callMemory base s 56).frame = regionSlice (stackRegion root 1504) 0 1056 := by
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change (⟨s.sp - 1056#64, 1056⟩ : Region) = _
  rw [layout.stack, BitVec.sub_sub]
  rfl

structure ExpandSeedAuthority (root base : Word) (s : Arm64.State) (authority : Authority) : Prop where
  stackRead : ∀ p, (stackRegion root 1504).Contains p → authority.readable p
  stackWrite : ∀ p, (stackRegion root 1504).Contains p → authority.writable p
  imageRead : ∀ p, (callMemory base s 56).image.Contains p → authority.readable p
  imageExec : ∀ p, (callMemory base s 56).image.Contains p → s.mem.perm p = some Arm64.Perm.rx →
    authority.executable p

set_option maxRecDepth 8192 in
theorem ExpandSeedLayout.admit {root base s seed authority} (layout : ExpandSeedLayout root base s)
    (grants : ExpandSeedAuthority root base s authority)
    (encoded : Crypto.HMACSHA256.EncodedByteList s.mem (s.readReg64 .x0) (seedDescriptor seed))
    (image : LinkedImage base s.mem) (pc : s.pc = base) (running : s.status = .Running) :
    CallerEntry base s (seedDescriptor seed) 56 authority := by
  let memory := callMemory base s 56
  let stack := stackRegion root 1504
  have valid := stackRegion_valid root 1504 layout.stackSpace
  have inputFits : 1056 + 56 ≤ stack.bytes := by change 1056 + 56 ≤ 1504; decide
  have outputFits : 1216 + 64 ≤ stack.bytes := by change 1216 + 64 ≤ 1504; decide
  have frameFits : 0 + 1056 ≤ stack.bytes := by change 0 + 1056 ≤ 1504; decide
  have inFrame (p : Word) (hit : memory.frame.Contains p) : stack.Contains p :=
    regionSlice_inside stack 0 1056 valid frameFits p (layout.frameRegion ▸ hit)
  have inInput (p : Word) (hit : memory.input.Contains p) : stack.Contains p :=
    regionSlice_inside stack 1056 56 valid inputFits p (layout.inputRegion ▸ hit)
  have inOutput (p : Word) (hit : memory.digest.Contains p) : stack.Contains p :=
    regionSlice_inside stack 1216 64 valid outputFits p (layout.outputRegion ▸ hit)
  have frameSpace : 1056 ≤ s.sp.toNat := by
    rw [layout.stack, BitVec.toNat_sub]
    have wide := root.isLt
    have fits := layout.stackSpace
    change 1056 ≤ (2^64 - 448 + root.toNat) % 2^64
    omega
  have inputAligned : memory.input.base.toNat % 8 = 0 := by
    change (s.readReg64 .x0).toNat % 8 = 0
    rw [layout.descriptor]
    have aligned := layout.stackAligned
    unfold Arm64.State.spAligned at aligned
    have mask : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
    have bits := congrArg BitVec.toNat mask
    rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at bits
    have sixteen : s.sp.toNat % 16 = 0 := bits
    omega
  refine ⟨?_, encoded, image, grants.imageExec, pc, layout.stackAligned, frameSpace, running⟩
  refine ⟨seedLayout seed, by change 56 < 2^64; decide, by change 56 ≤ 56; decide,
    layout.inputRegion.symm ▸ regionSlice_valid stack 1056 56 valid inputFits,
    layout.outputRegion.symm ▸ regionSlice_valid stack 1216 64 valid outputFits,
    layout.frameRegion.symm ▸ regionSlice_valid stack 0 1056 valid frameFits,
    layout.imageValid, inputAligned, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, grants.imageRead, ?_, ?_⟩
  · change (s.readReg64 .x1).toNat % 8 = 0
    rw [layout.destination]
    exact layout.destAligned
  · intro p hit
    exact regionSlices_disjoint stack 1056 56 1216 64 valid (by decide) outputFits p
      ⟨layout.inputRegion ▸ hit.2, layout.outputRegion ▸ hit.1⟩
  · intro p hit
    exact regionSlices_disjoint stack 0 1056 1216 64 valid (by decide) outputFits p
      ⟨layout.frameRegion ▸ hit.2, layout.outputRegion ▸ hit.1⟩
  · exact disjoint_subsets layout.separate inOutput (fun _ => id)
  · intro p hit
    exact regionSlices_disjoint stack 0 1056 1056 56 valid (by decide) inputFits p
      ⟨layout.frameRegion ▸ hit.1, layout.inputRegion ▸ hit.2⟩
  · exact disjoint_subsets layout.separate inFrame (fun _ => id)
  · exact fun p h => grants.stackRead p (inInput p h)
  · exact fun p h => grants.stackRead p (inFrame p h)
  · exact fun p h => grants.stackWrite p (inFrame p h)
  · exact fun p h => grants.stackWrite p (inOutput p h)

end Crypto.Ed25519.PublicKey.ARM64
