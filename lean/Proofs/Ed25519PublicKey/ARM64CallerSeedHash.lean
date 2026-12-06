import Proofs.Ed25519PublicKey.ARM64CallerIVLiteral
import Proofs.Ed25519PublicKey.ARM64CallerSeedInput
import Proofs.SHA512Block.ARM64SeedWrapperHash

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (CallerGeometry)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.SHA512Block.ARM64

set_option maxRecDepth 8192 in
theorem publicKey_seedHash_fromIV {windows base s} {seed : Vector UInt8 32}
    (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (loaded : InitHashLoaded windows base s)
    (input : ∀ i : Fin 32,
      let copy := updateCopyStart (wrapperUpdateEntry (expandSHAEntry windows (publicKeyExpandEntry s)))
      copy.mem.read8 (copy.readReg64 .x20 + BitVec.ofNat 64 i.val) = (seed[i.val]'(i.isLt)).toBitVec) :
    SeedWrapperSource (expandSHAEntry windows (publicKeyExpandEntry s)) seed :=
  ⟨input, wrapperInputHash_fromIV path.expand.wrapper (publicKey_initHashWord path geometry scope loaded)⟩

set_option maxRecDepth 8192 in
theorem publicKey_seedHash_fromCaller {windows base s} {seed : Vector UInt8 32}
    (path : PublicKeyPlacement windows base s)
    (geometry : CallerGeometry (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1))
    (aligned : s.spAligned = true) (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (read : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → (s.mem.perm p).r = true)
    (stable : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p → s.mem.isLazyFree p = false)
    (write : ∀ p, (stackAllocation (armProfile windows) s.sp).Contains p →
      ((s.mem.perm p).w && !(s.mem.perm p).x) = true)
    (source : ∀ i : Fin 4, s.mem.canRead (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (loadedSeed : CallerSeedLoaded s seed) (loadedIV : InitHashLoaded windows base s) :
    SeedWrapperSource (expandSHAEntry windows (publicKeyExpandEntry s)) seed := by
  have descriptor :=
    publicKey_descriptorPlacement path geometry aligned frameAligned read stable write source scope loadedSeed
  exact publicKey_seedHash_fromIV path geometry scope loadedIV
    (publicKey_seedCopy_fromDescriptor path descriptor.1 descriptor.2)

end Crypto.Ed25519.PublicKey.ARM64
