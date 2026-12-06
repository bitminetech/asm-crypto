import Reference.Ed25519FePow
import Proofs.Ed25519PublicKey.RISCV64PowerControl

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Ed25519.PublicKey.RISCV64 (exponentProbe exponentProbe_effect)

private theorem exponent_index : ∀ i : Fin 255,
    ((BitVec.ofNat 64 i.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (i.val / 64)) ∧
      (BitVec.ofNat 64 i.val).toNat % 64 = i.val % 64 := by decide +kernel

theorem exponent_value (s : CPU) (i : Fin 255) (e : Nat)
    (index : s.reg 9#5 = BitVec.ofNat 64 i.val)
    (word : s.mem.read64 (s.reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64))) = exponentWord e (i.val / 64)) :
    Crypto.Ed25519.PublicKey.RISCV64.exponentBit s = e.testBit i.val := by
  unfold Crypto.Ed25519.PublicKey.RISCV64.exponentBit
  dsimp only
  rw [index, (exponent_index i).1, BitVec.add_comm (BitVec.ofNat 64 (8 * (i.val / 64))), word,
    (exponent_index i).2, BitVec.getLsbD_ushiftRight, Nat.add_zero]
  exact exponentBit e i.val

theorem selected_path (s : CPU) (i : Fin 255) (e : Nat)
    (index : s.reg 9#5 = BitVec.ofNat 64 i.val)
    (word : s.mem.read64 (s.reg 18#5 + BitVec.ofNat 64 (8 * (i.val / 64))) = exponentWord e (i.val / 64)) :
    (exponentProbe s).pc = s.pc + (if e.testBit i.val then 24#64 else 34#64) ∧
      (exponentProbe s).mem = s.mem := by
  have route := exponentProbe_effect s
  exact ⟨by rw [route.pc, exponent_value s i e index word], route.memory⟩

end Crypto.Ed25519.FePow.RISCV64
