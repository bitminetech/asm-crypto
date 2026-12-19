import Proofs.Secp256k1Verify.X86Calculation
import Proofs.Secp256k1Verify.X86Decide
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace)
open Crypto.P256.ModAdd (Words)
open PublicKey (orderWords orderWords_value valid)
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000

open Sign.X86_64 (modulusWordsAt Allowed)

variable {base a s}

theorem ScalarContext.order_words (h : ScalarContext base a (s.regs.get .rsp) (s.regs.get .r15) s) :
    modulusWordsAt s = orderWords := by
  apply Crypto.P256.PointLoad.words_value_injective
  rw [orderWords_value]
  change (Crypto.P256.ModMul.X86_64.readLimbs s.mem (s.regs.get .r15)).value = _
  rw [x86_limbs]
  exact h.data.literal.modulus

theorem ScalarContext.read_pool (h : ScalarContext base a (s.regs.get .rsp) (s.regs.get .r15) s) :
    Allowed a false (s.regs.get .r15) := by
  intro i
  have table : Crypto.P256.PointLoad.X86_64.Readable a (orderRecord (s.regs.get .r15)) := ⟨h.table.extent,h.table.read⟩
  exact Crypto.P256.PointLoad.X86_64.permits_read table (8 * i.val) 8 (by change 8 * i.val+8 ≤ 104; omega)

theorem ScalarContext.read_slot (h : ScalarContext base a (s.regs.get .rsp) (s.regs.get .r15) s)
    (off : Nat) (fit : off + 32 ≤ 832) :
    Allowed a false (s.regs.get .rsp + BitVec.ofNat 64 off) := by
  have w := h.point.mul.window
  have p := (w.permit (w.toSpace.slot off 32 fit)).1
  intro i
  exact Crypto.P256.PointLoad.X86_64.permits_read p (8 * i.val) 8
    (by change 8 * i.val+8 ≤ 32; omega)

theorem ScalarContext.write_slot (h : ScalarContext base a (s.regs.get .rsp) (s.regs.get .r15) s)
    (off : Nat) (fit : off + 32 ≤ 832) :
    Allowed a true (s.regs.get .rsp + BitVec.ofNat 64 off) := by
  have w := h.point.mul.window
  have p := (w.permit (w.toSpace.slot off 32 fit)).2
  intro i
  exact Crypto.P256.PointLoad.X86_64.permits_write p (8 * i.val) 8
    (by change 8 * i.val+8 ≤ 32; omega)

end Crypto.Secp256k1.Verify.X86_64
