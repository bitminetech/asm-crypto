import Proofs.BlsG2Uncompress.RISCVHeaderBranches
import Proofs.BlsG2Uncompress.ARMInfinityBytes

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (scalar)
open Crypto.RISCV64 (CPU Addr Width reg_put reg_advance reg_zero pc_put pc_advance)

private def firstBytes : List Op :=
  [.loadUnsignedWord 5 9 0, insn (.srli 5 5 8) 4,
   .loadUnsignedWord 6 9 4, insn (.slli 6 6 24) 4, insn (.or 5 5 6) 4]

private def foldWord (offset : Nat) : List Op :=
  [insn (.load .double 6 9 (BitVec.ofNat 64 offset)) 4, insn (.or 5 5 6) 4]

def tailScan : List Op := firstBytes ++ ([8, 16, 24, 32, 40, 48, 56, 64, 72, 80, 88].map foldWord).flatten

theorem tail_scan_code : (code.drop 23).take 27 = tailScan := by decide +kernel

def tailValue (m : Arm64.Memory) (p : Addr) : Addr :=
  (((m.read32 p).zeroExtend 64 >>> (8 : Nat)) ||| ((m.read32 (p + 4)).zeroExtend 64 <<< (24 : Nat))) |||
    m.read64 (p + 8) ||| m.read64 (p + 16) ||| m.read64 (p + 24) |||
    m.read64 (p + 32) ||| m.read64 (p + 40) ||| m.read64 (p + 48) |||
    m.read64 (p + 56) ||| m.read64 (p + 64) ||| m.read64 (p + 72) |||
    m.read64 (p + 80) ||| m.read64 (p + 88)

structure Scanned (s t : CPU) : Prop where
  value : t.reg 5#5 = tailValue s.mem (s.reg 9#5)
  pc : t.pc = s.pc + 108#64
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  header : t.reg 19#5 = s.reg 19#5
  memory : t.mem = s.mem

set_option maxRecDepth 17000 in
set_option maxHeartbeats 11000000 in
theorem scan_tail (s : CPU) : Scanned s (execute tailScan s) := by
  constructor <;> simp (config := {decide := true}) [tailScan, foldWord, firstBytes, execute, insn, Op.step, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Width.load, reg_put, pc_put, pc_advance, reg_advance, BitVec.add_assoc, tailValue]

private theorem low_bytes (m : Arm64.Memory) (p : Addr) :
    (m.read32 p).zeroExtend 64 >>> (8 : Nat) = 0#64 ↔
      m.read16 (p + 2) = 0#16 ∧ m.read8 (p + 1) = 0#8 := by
  have masked (b3 b2 b1 b0 : BitVec 8) :
      (b3 ++ b2 ++ b1 ++ b0).zeroExtend 64 >>> (8 : Nat) = 0#64 ↔
        b3 ++ b2 = 0#(8 + 8) ∧ b1 = 0#8 := by
    simp only [← BitVec.toNat_inj, BitVec.toNat_zero, BitVec.toNat_ushiftRight,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    repeat' rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt (BitVec.isLt _), Nat.shiftLeft_eq]
    rw [Nat.shiftRight_eq_div_pow]
    change _ / 256 = 0 ↔ _ = 0 ∧ _ = 0
    have low := b0.isLt
    omega
  simp only [Arm64.Memory.read32, Arm64.Memory.read16, BitVec.add_assoc, BitVec.add_zero,
    show (2 : Addr) + 1#64 = 3#64 from rfl]
  exact masked (m.read8 (p + 3#64)) (m.read8 (p + 2#64)) (m.read8 (p + 1#64)) (m.read8 p)

private theorem high_bytes (w : BitVec 32) :
    w.zeroExtend 64 <<< (24 : Nat) = 0#64 ↔ w = 0#32 := by
  constructor
  · intro h
    have n := congrArg BitVec.toNat h
    rw [BitVec.toNat_shiftLeft, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64), Nat.shiftLeft_eq, Nat.mod_eq_of_lt] at n
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_zero] at n ⊢
      omega
    · have bound := w.isLt
      omega
  · rintro rfl
    rfl

private theorem same_scan (m : Arm64.Memory) (p : Addr) :
    tailValue m p = 0#64 ↔ Crypto.BlsG2Uncompress.ARM64.tailValue m p = 0#64 := by
  have toZero (n : Nat) (small : n ≤ 64) (w : BitVec n) : w.zeroExtend 64 = 0#64 ↔ w = 0#n := by
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      simpa only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le small, BitVec.toNat_zero]
        using congrArg BitVec.toNat h
    · rintro rfl; simp
  simp only [tailValue, Crypto.BlsG2Uncompress.ARM64.tailValue,
    BitVec.or_eq_zero_iff, low_bytes, high_bytes, and_assoc,
    toZero 8 (by decide), toZero 16 (by decide), toZero 32 (by decide)]
  rw [and_left_comm]

theorem scanned_infinity_bytes (m : Arm64.Memory) (p : Addr) :
    tailValue m p = 0#64 ↔ EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes
      (Crypto.BlsG2Uncompress.ARM64.readMemoryBytes m p)) 1 = true :=
  (same_scan m p).trans (Crypto.BlsG2Uncompress.ARM64.tail_value_eq m p)

#print axioms tail_scan_code
#print axioms scan_tail
#print axioms scanned_infinity_bytes

end Crypto.BlsG2Uncompress.RISCV64
