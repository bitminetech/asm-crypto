import Proofs.X25519Invert.ARM64CallResources

namespace Crypto.X25519.Invert.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (routineImage)

def exponentImage (base : BitVec 64) : Arm64.Program :=
  routineImage [exponentBytes] (base + BitVec.ofNat 64 exponentOffset)

theorem loaded_table_limb {base : BitVec 64} {m : Arm64.Memory}
    (loaded : (exponentImage base).CodeLoaded m) (limb : Nat) (fits : limb < 4) :
    let address := base + BitVec.ofNat 64 exponentOffset + BitVec.ofNat 64 (8 * limb)
    m.canRead address 8 = true ∧ m.read64 address = exponentWord limb := by
  let address := base + BitVec.ofNat 64 exponentOffset + BitVec.ofNat 64 (8 * limb)
  have byteAt (j : Nat) (hj : j < 8) :
      m.read8 (address + BitVec.ofNat 64 j) = exponentBytes[8 * limb + j]!.toBitVec ∧
      m.perm (address + BitVec.ofNat 64 j) = some Arm64.Perm.rx ∧
      m.isLazyFree (address + BitVec.ofNat 64 j) = false := by
    have room : 8 * limb + j < (exponentImage base).code.length := by
      change 8 * limb + j < 32
      omega
    have fact := (codeLoaded_iff.mp loaded).2.2 _ room
    have atByte : address + BitVec.ofNat 64 j =
        (exponentImage base).base + BitVec.ofNat 64 (8 * limb + j) := by
      change (base + BitVec.ofNat 64 exponentOffset + BitVec.ofNat 64 (8 * limb)) +
        BitVec.ofNat 64 j = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    rw [atByte]
    have h : 8 * limb + j < exponentBytes.size := by
      change 8 * limb + j < 32
      omega
    rw [getElem!_pos exponentBytes _ h]
    simpa [exponentImage, routineImage, Crypto.HMACSHA256.ARM64.programAt, Array.getElem_toList] using fact
  have b0 := byteAt 0 (by decide)
  have b1 := byteAt 1 (by decide)
  have b2 := byteAt 2 (by decide)
  have b3 := byteAt 3 (by decide)
  have b4 := byteAt 4 (by decide)
  have b5 := byteAt 5 (by decide)
  have b6 := byteAt 6 (by decide)
  have b7 := byteAt 7 (by decide)
  simp only [BitVec.add_zero] at b0 b1 b2 b3 b4 b5 b6 b7
  change m.canRead address 8 = true ∧ m.read64 address = exponentWord limb
  constructor
  · simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Arm64.Perm.rx, BitVec.add_assoc, b0.2.1, b1.2.1, b2.2.1, b3.2.1, b4.2.1, b5.2.1, b6.2.1, b7.2.1,
      b0.2.2, b1.2.2, b2.2.2, b3.2.2, b4.2.2, b5.2.2, b6.2.2, b7.2.2]
  · simp only [Arm64.Memory.read64, BitVec.add_zero]
    rw [b0.1, b1.1, b2.1, b3.1, b4.1, b5.1, b6.1, b7.1]
    interval_cases limb <;> decide +kernel

end Crypto.X25519.Invert.ARM64
