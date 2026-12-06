import Proofs.Ed25519PublicKey.ARM64CallerDescriptor
import Proofs.SHA512Block.ARM64SeedWrapperDescriptor

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.SHA512Block.ARM64

set_option maxRecDepth 8192 in
theorem publicKey_seedCopy_fromDescriptor {windows base s} {seed : Vector UInt8 32} (path : PublicKeyPlacement windows base s)
    (desc : CallerDescriptorPlacement windows s)
    (payload : ∀ i : Fin 32, let sha := expandSHAEntry windows (publicKeyExpandEntry s)
      sha.mem.read8 (sha.readReg64 .x0 + 24#64 + BitVec.ofNat 64 i.val) = (seed[i.val]'(i.isLt)).toBitVec) :
    ∀ i : Fin 32,
      let copy := updateCopyStart (wrapperUpdateEntry (expandSHAEntry windows (publicKeyExpandEntry s)))
      copy.mem.read8 (copy.readReg64 .x20 + BitVec.ofNat 64 i.val) = (seed[i.val]'(i.isLt)).toBitVec := by
  let entry := publicKeyExpandEntry s
  let sha := expandSHAEntry windows entry
  let update := wrapperUpdateEntry sha
  let copy := updateCopyStart update
  have stack : sha.readReg64 .x0 = sha.sp :=
    (expandArgumentDescriptor windows entry).trans (expandArgumentStack windows entry).symm
  have before := wrapperDescriptor_atUpdate path.expand.wrapper stack
  have off : sha.mem.read64 (sha.sp + 8#64) = 24#64 :=
    (congrArg (fun p => sha.mem.read64 (p + 8#64)) stack.symm).trans
      (expandDescriptorOffset windows entry desc.header desc.payload)
  have readOffset : update.mem.read64 (sha.sp + 8#64) = 24#64 := by
    rw [← off]
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact before.2.2 ⟨8 + j.val, by have := j.isLt; omega⟩
  have arrived := updateCopy_readsDescriptor update path.expand.wrapper.update sha.sp before.1 before.2.1
    (contextUpdate sha) readOffset
  intro i
  change copy.mem.read8 (copy.readReg64 .x20 + BitVec.ofNat 64 i.val) = _
  have same : update.mem.cells (sha.sp + 24#64 + BitVec.ofNat 64 i.val) =
      sha.mem.cells (sha.sp + 24#64 + BitVec.ofNat 64 i.val) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
    exact before.2.2 ⟨24 + i.val, by have := i.isLt; omega⟩
  rw [show copy.readReg64 .x20 = sha.sp + 24#64 from arrived.1]
  unfold Arm64.Memory.read8
  rw [arrived.2 i, same, ← stack]
  exact payload i

end Crypto.Ed25519.PublicKey.ARM64
