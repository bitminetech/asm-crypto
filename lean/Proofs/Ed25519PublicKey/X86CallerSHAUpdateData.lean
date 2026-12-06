import Proofs.Ed25519PublicKey.X86CallerSHAInit
import Proofs.Ed25519PublicKey.X86SeedWrapperSeedMemory

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority)

open Crypto.Ed25519.PublicKey (CallerGeometry stackAllocation literalRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)

set_option maxRecDepth 8192 in
theorem publicKeySHA_initReferenceRead {windows base auth s seed}
    (caller : CallerSHAInitMemory windows base auth s) (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    SeedInitReferenceRead (imageBase windows base .sha512) (expandSHAEntry windows (publicExpandEntry s)) := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let image := imageBase windows base .sha512
  have stack : sha.regs.get .rsp = s.regs.get .rsp - 384#64 := by
    rw [show sha.regs.get .rsp = _ from seedData.data.stack,
      (publicKeyExpandEntry_fromMemory caller.expand.top).stack, BitVec.sub_sub]
    rfl
  refine ⟨?_, ?_⟩
  · intro j
    let pool := literalRegion (x86Profile windows) base .initialHash
    let frame := stackAllocation (x86Profile windows) (s.regs.get .rsp)
    let p := image + 0x990#64 + BitVec.ofNat 64 j.val
    let ctx := sha.regs.get .rsp - 264#64
    have iv : image + 0x990#64 = pool.base := by
      cases windows <;> simp only [image, pool, imageBase, literalRegion, x86Profile, BitVec.add_assoc] <;> rfl
    have here : pool.Contains p := by
      have fits : j.val < pool.bytes := by cases windows <;> exact j.isLt
      have inside := caller_region_contains_offset pool (geometry.literalExtent .initialHash) j.val fits
      simpa only [p, iv] using inside
    have ctxBase : ctx = frame.base + BitVec.ofNat 64 768 := by
      have baseFrame : frame.base = s.regs.get .rsp - 1416#64 := by cases windows <;> rfl
      change sha.regs.get .rsp - 264#64 = _
      rw [stack, baseFrame, BitVec.sub_sub]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    change 72 ≤ (p - ctx).toNat
    let delta := (p - ctx).toNat
    by_contra! close
    have fits : 768 + delta < frame.bytes := by
      have width : frame.bytes = 1416 := by cases windows <;> rfl
      rw [width]
      change delta < 72 at close
      omega
    have position : frame.base + BitVec.ofNat 64 (768 + delta) = p := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← ctxBase]
      exact address_reconstruct ctx p
    have member := caller_region_contains_offset frame geometry.stackValid _ fits
    rw [position] at member
    exact geometry.literalStack .initialHash p ⟨here, member⟩
  · exact (caller.wrapperCode.code 31 (by decide +kernel)).1

set_option maxRecDepth 8192 in
theorem publicKeySHA_updateData {windows base auth s seed}
    (caller : CallerSHAInitMemory windows base auth s) (seedData : CallerHashSeed windows s seed)
    (initRef : SeedInitReferenceRead (imageBase windows base .sha512) (expandSHAEntry windows (publicExpandEntry s)))
    (updateCode : CodeAuthority updateImage (imageBase windows base .sha512 + 176#64) auth) :
    let update := wrapperUpdateEntry (expandSHAEntry windows (publicExpandEntry s))
    SeedUpdateData update ∧ updateOffsetWord (updateSaved update) = 24#64 := by
  let sha := expandSHAEntry windows (publicExpandEntry s)
  let update := wrapperUpdateEntry sha
  let image := imageBase windows base .sha512
  have memory := publicKeySHAInit_memory caller seedData
  have canonicalAt (n : Nat) (fit : n < (updateImage.map Array.size).sum) :
      canonical (image + 176#64 + BitVec.ofNat 64 n) = true := (updateCode.code n fit).1
  have start : canonical (image + 176#64) = true := by simpa using canonicalAt 0 (by decide +kernel)
  have entry : WrapperUpdateEntryView image sha := seedWrapperUpdate_entryView memory initRef start
  have descriptor : sha.regs.get .rdi = sha.regs.get .rsp + 8#64 := by
    rw [show sha.regs.get .rdi = _ from seedData.data.descriptor, show sha.regs.get .rsp = _ from seedData.data.stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have target (n : Nat) (fit : n < (updateImage.map Array.size).sum) :
      canonical (update.rip + BitVec.ofNat 64 n) = true := by
    rw [show update.rip = _ from entry.pc]
    exact canonicalAt n fit
  exact seedWrapper_updateData memory initRef entry descriptor seedData.data.length seedData.data.offset
    (target 126 (by decide +kernel)) (target 156 (by decide +kernel))
    (target 167 (by decide +kernel)) (target 189 (by decide +kernel))

end Crypto.Ed25519.PublicKey.X86_64
