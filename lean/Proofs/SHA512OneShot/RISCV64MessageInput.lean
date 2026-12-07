import Proofs.SHA512OneShot.RISCV64MessageCodec
import Proofs.SHA512OneShot.RISCV64CompressorResult
import Proofs.SHA512OneShot.RISCV64UpdateControl

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU Memory)
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (blockAt messageBlocks messageBlocks_length)
open Crypto.SHA512Block.RISCV64 (inputBytes messageWord wordOffset)
open EthLib.Base.ByteOrder (ofBE)

/-- The native block count and copied tail split exactly the admitted descriptor length. -/
theorem fullBlocks (message : ByteList) (fit : message.bytes.size < 2 ^ 64) :
    (BitVec.ofNat 64 message.bytes.size >>> 7) = BitVec.ofNat 64 (messageBlocks message.bytes.data).length := by
  apply BitVec.eq_of_toNat_eq
  rw [messageBlocks_length, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fit, Nat.shiftRight_eq_div_pow]
  change message.bytes.size / 128 = (message.bytes.size / 128) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega : message.bytes.size / 128 < 2 ^ 64)]

theorem fullBytes (count : BitVec 64) : ((count >>> 7) <<< 7).toNat = count.toNat / 128 * 128 := by
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have fit := count.isLt
  exact Nat.mod_eq_of_lt (by omega)

end Crypto.SHA512OneShot.RISCV64
