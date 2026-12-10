import Proofs.Baseline

namespace Crypto.BlsG1Uncompress.RISCV64

theorem wire_compressed (header : BitVec 8) :
    (header.zeroExtend 64 &&& 128#64 ≠ 0#64) ↔ (UInt8.ofBitVec header &&& 0x80 ≠ 0) := by
  have law : ∀ n : Fin 256,
      ((BitVec.ofNat 8 n.val).zeroExtend 64 &&& 128#64 ≠ 0#64) ↔
      (UInt8.ofBitVec (BitVec.ofNat 8 n.val) &&& 0x80 ≠ 0) := by decide +kernel
  simpa using law header.toFin

theorem wire_finite (header : BitVec 8) :
    (header.zeroExtend 64 &&& 64#64 = 0#64) ↔ (UInt8.ofBitVec header &&& 0x40 = 0) := by
  have law : ∀ n : Fin 256,
      ((BitVec.ofNat 8 n.val).zeroExtend 64 &&& 64#64 = 0#64) ↔
      (UInt8.ofBitVec (BitVec.ofNat 8 n.val) &&& 0x40 = 0) := by decide +kernel
  simpa using law header.toFin

theorem wire_sign (header : BitVec 8) :
    ((header.zeroExtend 64 >>> (5 : Nat)) &&& 1#64) =
      BitVec.ofNat 64 (decide (UInt8.ofBitVec header &&& 0x20 ≠ 0)).toNat := by
  have law : ∀ n : Fin 256,
      (((BitVec.ofNat 8 n.val).zeroExtend 64 >>> (5 : Nat)) &&& 1#64) =
        BitVec.ofNat 64 (decide (UInt8.ofBitVec (BitVec.ofNat 8 n.val) &&& 0x20 ≠ 0)).toNat := by
    decide +kernel
  simpa using law header.toFin

theorem wire_infinity_header (header : BitVec 8) :
    UInt8.ofBitVec header = 0xc0 → header.zeroExtend 64 = 192#64 := by
  have law : ∀ n : Fin 256, UInt8.ofBitVec (BitVec.ofNat 8 n.val) = 0xc0 →
      (BitVec.ofNat 8 n.val).zeroExtend 64 = 192#64 := by decide +kernel
  simpa using law header.toFin

end Crypto.BlsG1Uncompress.RISCV64
