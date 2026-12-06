import Proofs.AES128GCMAE.ARMCode
import Proofs.AES128CTR.ARM64Linked
import Proofs.AES128CTR.ARM64Literals
import Proofs.AES128GHASH.ARM64.Encoding

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrCodeLoaded CtrLiteralsLoaded)
open Crypto.Poly1305.ARM64 (routineImage)

def aesBase (entry : BitVec 64) : BitVec 64 := entry - 0xb0#64
def hashBase (entry : BitVec 64) : BitVec 64 := entry + BitVec.ofNat 64 ghashOffset

structure CodeLoaded (base : BitVec 64) (m : Arm64.Memory) : Prop where
  wrapper : ((routineImage instructions) base).CodeLoaded m
  aes : CtrCodeLoaded (aesBase base) m
  literals : CtrLiteralsLoaded (aesBase base) m
  hash : (AES128GHASH.ARM64.image (hashBase base)).CodeLoaded m

theorem linked_addresses (base : BitVec 64) :
    CtrRoutine.expand.address (aesBase base) = base + BitVec.ofNat 64 expandOffset ∧
    CtrRoutine.encrypt.address (aesBase base) = base + BitVec.ofNat 64 encryptOffset ∧
    CtrRoutine.xor.address (aesBase base) = base + BitVec.ofNat 64 ctrOffset := by
  change base - 0xb0#64 + 0x3f0#64 = base + 0x340#64 ∧
    base - 0xb0#64 + 0x5f0#64 = base + 0x540#64 ∧
    base - 0xb0#64 + 0x4f0#64 = base + 0x440#64
  bv_omega

end Crypto.AES128GCMAE.ARM64
