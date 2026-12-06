import Proofs.SHA512OneShot.RISCV64MessageInput

namespace Crypto.SHA512OneShot

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks messageBlocks_length)

theorem fullBlockBytes (m : ByteList) (fits : m.bytes.size < 2^64) :
    BitVec.ofNat 64 (messageBlocks m.bytes.data).length <<< 7 =
      BitVec.ofNat 64 (128 * (messageBlocks m.bytes.data).length) := by
  apply BitVec.eq_of_toNat_eq
  have divFits : m.bytes.data.size / 128 < 2 ^ 64 := by
    change m.bytes.size / 128 < 2^64
    omega
  rw [messageBlocks_length, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt divFits, Nat.shiftLeft_eq, Nat.mul_comm (m.bytes.data.size / 128)]

theorem tailInPayload (m : ByteList) (i : Nat) (tail : i < m.bytes.size % 128) :
    128 * (messageBlocks m.bytes.data).length + i < m.bytes.size := by
  rw [messageBlocks_length]
  have original := Nat.mod_add_div m.bytes.size 128
  change 128 * (m.bytes.size / 128) + i < m.bytes.size
  omega

end Crypto.SHA512OneShot
