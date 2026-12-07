import Proofs.SHA512Blocks.ARM64OrdinaryInit
import Proofs.SHA512Blocks.ARM64UpdateAdmission

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Baseline (Region)
open Crypto.Reference.SHA512Block (Word)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)

def rootBlockAddresses {base : Word} (call : Invocation base) : Addresses :=
  ⟨call.memory.frame.base + 752#64,
    call.memory.input.base + BitVec.ofNat 64 call.message.offset, call.memory.frame.base + 736#64⟩

def rootBlockCount {base : Word} (call : Invocation base) : Word :=
  BitVec.ofNat 64 (call.message.bytes.size / 128)

def rootBlockFrame {base : Word} (call : Invocation base) : Region :=
  regionSlice call.memory.frame 0 640

def rootBlockCode {base : Word} (call : Invocation base) : Region :=
  regionSlice call.memory.image 704 932

def rootBlockConstants {base : Word} (call : Invocation base) : Region :=
  regionSlice call.memory.image 1640 640

def rootBlockLink {base : Word} (call : Invocation base) : Region :=
  regionSlice call.memory.image 340 0

private theorem addAligned {p : Word} {n : Nat} (a : p.toNat % 8 = 0) (b : n % 8 = 0) :
    (p + BitVec.ofNat 64 n).toNat % 8 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 8192 in
theorem rootBlockGeometry {base : Word} (call : Invocation base) :
    EntryMemory (rootBlockAddresses call) (rootBlockCount call) (rootBlockFrame call)
      (rootBlockCode call) (rootBlockConstants call) (rootBlockLink call) := by
  let stack := call.memory.frame
  let input := call.memory.input
  let image := call.memory.image
  let count := rootBlockCount call
  let a := rootBlockAddresses call
  let mem := call.caller.memory
  have stackMask : stack.base &&& 15#64 = 0#64 :=
    subAligned call.view.sp 1056 call.caller.stackSpace (by decide) (beq_iff_eq.mp call.caller.stackAligned)
  have stackAlign : stack.base.toNat % 8 = 0 := by
    have nat := congrArg BitVec.toNat stackMask
    rw [BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at nat
    change stack.base.toNat % 16 = 0 at nat
    omega
  have hash : a.hashRegion = regionSlice stack 752 64 := rfl
  have counter : a.countRegion = regionSlice stack 736 8 := rfl
  have fit : call.message.offset + 128 * count.toNat ≤ input.bytes := by
    have countBound : call.message.bytes.size / 128 < 2^64 := by have := mem.countFits; omega
    change call.message.offset + 128 * (BitVec.ofNat 64 (call.message.bytes.size / 128)).toNat ≤ input.bytes
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt countBound]
    have form := mem.layout.2.2.2
    have offset := mem.layout.2.2.1
    change _ ≤ call.extent
    have extent : call.message.size ≤ call.extent := mem.extent
    have chunks := Nat.div_mul_le_self call.message.bytes.size 128
    rw [Nat.mul_comm] at chunks
    omega
  have data : a.dataRegion count = regionSlice input call.message.offset (128 * count.toNat) := rfl
  have immutable (p : Word) (shared : (scope a count (rootBlockFrame call) (rootBlockCode call)
      (rootBlockConstants call) (rootBlockLink call)).shared p) :
      ¬ (scope a count (rootBlockFrame call) (rootBlockCode call) (rootBlockConstants call) (rootBlockLink call)).exclusive p := by
    intro write
    have writeStack : stack.Contains p := by
      rcases write with h | f
      · exact regionSlice_inside stack 752 64 mem.frameValid (by change 752 + 64 ≤ 1056; decide) p (hash ▸ h)
      · exact regionSlice_inside stack 0 640 mem.frameValid (by change 0 + 640 ≤ 1056; decide) p f
    rcases shared with source | ptr | text | constants | returnLink
    · exact mem.frameInput p ⟨writeStack, regionSlice_inside input _ _ mem.inputValid fit p (data ▸ source)⟩
    · have pointer : (regionSlice stack 736 8).Contains p := counter ▸ ptr
      rcases write with h | f
      · exact regionSlices_disjoint stack 736 8 752 64 mem.frameValid (by decide) (by change 752 + 64 ≤ 1056; decide) p ⟨pointer, hash ▸ h⟩
      · exact regionSlices_disjoint stack 0 640 736 8 mem.frameValid (by decide) (by change 736 + 8 ≤ 1056; decide) p ⟨f, pointer⟩
    · exact mem.frameImage p ⟨writeStack, regionSlice_inside image 704 932 mem.imageValid (by change 704 + 932 ≤ 2352; decide) p text⟩
    · exact mem.frameImage p ⟨writeStack, regionSlice_inside image 1640 640 mem.imageValid (by change 1640 + 640 ≤ 2352; decide) p constants⟩
    · have impossible : (rootBlockLink call).base.toNat ≤ p.toNat ∧ p.toNat < (rootBlockLink call).base.toNat + 0 :=
        returnLink
      omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, immutable⟩
  · exact ⟨addAligned stackAlign (show 752 % 8 = 0 by decide), addAligned mem.inputAligned mem.layout.2.1,
      addAligned stackAlign (show 736 % 8 = 0 by decide)⟩
  · rw [hash]
    exact regionSlice_valid stack 752 64 mem.frameValid (by change 752 + 64 ≤ 1056; decide)
  · rw [counter]
    exact regionSlice_valid stack 736 8 mem.frameValid (by change 736 + 8 ≤ 1056; decide)
  · rw [data]
    exact regionSlice_valid input _ _ mem.inputValid fit
  · exact regionSlice_valid stack 0 640 mem.frameValid (by change 0 + 640 ≤ 1056; decide)
  · exact regionSlice_valid image 704 932 mem.imageValid (by change 704 + 932 ≤ 2352; decide)
  · exact regionSlice_valid image 1640 640 mem.imageValid (by change 1640 + 640 ≤ 2352; decide)
  · exact regionSlice_valid image 340 0 mem.imageValid (by change 340 + 0 ≤ 2352; decide)
  · rw [hash]
    intro p hit
    exact regionSlices_disjoint stack 0 640 752 64 mem.frameValid (by decide) (by change 752 + 64 ≤ 1056; decide) p ⟨hit.2, hit.1⟩

end Crypto.SHA512Blocks.ARM64.Caller
