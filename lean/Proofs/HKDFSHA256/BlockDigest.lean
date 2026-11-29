import Proofs.HKDFSHA256.Layout
import Proofs.ARM64.ImportedExit

namespace Crypto.HKDFSHA256

open Crypto.ARM64.Imported Crypto.Reference EthLib.Cryptography.Hash

theorem hkdf_digest_byte (prk info : ByteList) (iteration capacity : Nat)
    (mem : Arm64.Memory) (dest : BitVec 64)
    (digest : memoryBytes32 mem dest = (hmacFinish (hkdfBlockInner prk info iteration capacity) (hmacKey prk)).map
      UInt8.toBitVec) (i : Fin (Hkdf.block prk.bytes info.bytes (iteration + 1)).size) :
    mem.read8 (dest + BitVec.ofNat 64 i.val) = (Hkdf.block prk.bytes info.bytes (iteration + 1))[i.val]!.toBitVec := by
  let h := hmacFinish (hkdfBlockInner prk info iteration capacity) (hmacKey prk)
  have size : (Hkdf.block prk.bytes info.bytes (iteration + 1)).size = 32 := Hmac.hmac_size _ _
  have fits : i.val < 32 := size ▸ i.isLt
  have vector := congrArg (fun v : Vector (BitVec 8) 32 => v[i.val]) digest
  have byte : (EthLib.Base.packBytes h)[i.val]! = h[i.val] := by
    have valid : i.val < (EthLib.Base.packBytes h).size := by
      change i.val < h.toArray.size
      simpa only [Vector.size_toArray] using fits
    rw [getElem!_pos (EthLib.Base.packBytes h) i.val valid]
    rfl
  have target := congrArg (fun a : ByteArray => a[i.val]!.toBitVec) (hkdfBlockFinish prk info iteration capacity)
  simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at vector
  exact vector.trans ((congrArg UInt8.toBitVec byte).symm.trans target)

end Crypto.HKDFSHA256
