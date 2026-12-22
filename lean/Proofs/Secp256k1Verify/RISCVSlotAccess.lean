import Proofs.Secp256k1Verify.RISCVCalculation
import Proofs.Secp256k1Verify.RISCVDecide
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open PublicKey (orderWords orderWords_value valid)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

open Sign.RISCV64 (wordsAt Readable StoreAccess)

variable {base s}

theorem ScalarContext.order_words (h : ScalarContext base (s.reg 2) (s.reg 25) s) :
    wordsAt s (s.reg 25) = orderWords := by
  apply Crypto.P256.PointLoad.words_value_injective
  rw [orderWords_value]
  exact h.data.literal.modulus

theorem ScalarContext.read_pool (h : ScalarContext base (s.reg 2) (s.reg 25) s) :
    Readable s.mem (s.reg 25) := by
  intro i
  exact PointAdd.RISCV64.read64_granted _ _ h.table h.data.shape.aligned (8 * i.val) (by omega)
    (by change 8 * i.val+8 ≤ 104; omega)

theorem ScalarContext.read_slot (h : ScalarContext base (s.reg 2) (s.reg 25) s)
    (off : Nat) (al : off % 8 = 0) (fit : off + 32 ≤ 832) :
    Readable s.mem (s.reg 2 + BitVec.ofNat 64 off) := by
  have w := h.point.mul.window
  have p := (w.permit (w.toSpace.slot off 32 fit)).1
  intro i
  exact PointAdd.RISCV64.read64_granted _ _ p (w.toSpace.slot_align _ _ al) (8 * i.val) (by omega)
    (by change 8 * i.val+8 ≤ 32; omega)

theorem ScalarContext.write_slot (h : ScalarContext base (s.reg 2) (s.reg 25) s)
    (off : Nat) (al : off % 8 = 0) (fit : off + 32 ≤ 832) :
    StoreAccess s (BitVec.ofNat 64 off) := by
  have w := h.point.mul.window
  have p := (w.permit (w.toSpace.slot off 32 fit)).2
  intro i
  exact PointAdd.RISCV64.write64_granted _ _ p (w.toSpace.slot_align _ _ al) (8 * i.val) (by omega)
    (by change 8 * i.val+8 ≤ 32; omega)

end Crypto.Secp256k1.Verify.RISCV64
