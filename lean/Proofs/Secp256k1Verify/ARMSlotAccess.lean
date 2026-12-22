import Proofs.Secp256k1Verify.ARMCalculation
import Proofs.Secp256k1Verify.ARMDecide
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.ModAdd (Words)
open PublicKey (orderWords orderWords_value valid)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

open Sign.ARM64 (loadAt)

variable {base s}

theorem ScalarContext.order_words (h : ScalarContext base (s.sp) (s.readReg64 .x26) s) :
    readLimbs s.mem (loadAt s) = orderWords := by
  apply Crypto.P256.PointLoad.words_value_injective
  rw [orderWords_value]
  exact h.data.literal.modulus

theorem ScalarContext.read_pool (h : ScalarContext base (s.sp) (s.readReg64 .x26) s) :
    Reads s.mem (s.readReg64 .x26) := by
  intro i
  exact Crypto.ARM64.Imported.caller_region_read _ _ h.table.valid h.table.read (8 * i.val) 8
    (by change 8 * i.val+8 ≤ 104; omega)

theorem ScalarContext.read_slot (h : ScalarContext base (s.sp) (s.readReg64 .x26) s)
    (off : Nat) (fit : off + 32 ≤ 832) :
    Reads s.mem (s.sp + BitVec.ofNat 64 off) := by
  have w := h.point.mul.window
  have p := (w.permit (w.toSpace.slot off 32 fit)).1
  intro i
  exact Crypto.ARM64.Imported.caller_region_read _ _ p.valid p.read (8 * i.val) 8
    (by change 8 * i.val+8 ≤ 32; omega)

theorem ScalarContext.write_slot (h : ScalarContext base (s.sp) (s.readReg64 .x26) s)
    (off : Nat) (fit : off + 32 ≤ 832) :
    WriteBlock s.mem (s.sp + BitVec.ofNat 64 off) := by
  have w := h.point.mul.window
  have p := (w.permit (w.toSpace.slot off 32 fit)).2
  have wr := ModPow.ARM64.writable_block _ _ 0 p.valid p.write (by exact Nat.le_refl 32)
  rw [BitVec.add_zero] at wr
  exact wr

end Crypto.Secp256k1.Verify.ARM64
