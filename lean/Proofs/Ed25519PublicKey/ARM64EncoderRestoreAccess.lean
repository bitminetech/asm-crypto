import Proofs.Ed25519PublicKey.ARM64EncodeReplay

namespace Crypto.Ed25519.PublicKey.ARM64

structure EncoderRestoreAccess (s : Arm64.State) : Prop where
  aligned : (((s.sp + 96#64) &&& 15#64 == 0#64) = true)
  read : ∀ i : Fin 12, s.mem.canRead (s.sp + 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

end Crypto.Ed25519.PublicKey.ARM64
