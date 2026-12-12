import Proofs.KzgRootsOfUnity.Qualified.RISCVLog

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64

theorem shift_count (k : Nat) (positive : 1 ≤ k) (small : k ≤ 32) :
    ((BitVec.ofNat 64 k).setWidth 6).toNat = k ∧
      ((BitVec.ofNat 64 (64 - k)).setWidth 6).toNat = 64 - k := by
  constructor <;>
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show k < 64 by omega),
      Nat.mod_eq_of_lt (show 64 - k < 64 by omega)]

theorem exponent_shift_words (s : CPU) (k : Nat) (positive : 1 ≤ k) (small : k ≤ 32)
    (count : s.reg 5 = BitVec.ofNat 64 k) (complement : s.reg 6 = BitVec.ofNat 64 (64 - k)) :
    let out := runCode exponentShift s
    out.reg 12 = shiftWindow (s.reg 12) (s.reg 13) k ∧
    out.reg 13 = shiftWindow (s.reg 13) (s.reg 14) k ∧
    out.reg 14 = shiftWindow (s.reg 14) (s.reg 15) k ∧
    out.reg 15 = s.reg 15 >>> k ∧
    out.pc = s.pc + 40#64 ∧ out.mem = s.mem := by
  have right : ((s.reg 5).setWidth 6).toNat = k := by rw [count]; exact (shift_count k positive small).1
  have left : ((s.reg 6).setWidth 6).toNat = 64 - k := by rw [complement]; exact (shift_count k positive small).2
  change (s.reg 5#5).toNat % 64 = k at right
  change (s.reg 6#5).toNat % 64 = 64 - k at left
  simp (config := {decide := true}) [exponentShift, cross, runCode, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    shiftWindow, right, left, BitVec.add_assoc]

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
