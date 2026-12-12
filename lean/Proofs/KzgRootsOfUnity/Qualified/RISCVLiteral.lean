import Proofs.KzgRootsOfUnity.Qualified.RISCVFragments
import Proofs.KzgRootsOfUnity.Qualified.RISCVShift

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64
open Crypto.Kzg.FrPow (limb)

def exponentAddress (base : Addr) : Addr := base + BitVec.ofNat 64 riscvExponentOffset
def oneAddress (base : Addr) : Addr := base + BitVec.ofNat 64 riscvOneOffset

private theorem complement_word (k : Nat) (bound : k ≤ 32) :
    (64#64 : Addr) - BitVec.ofNat 64 k = BitVec.ofNat 64 (64 - k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem exponent_address {base : Addr} {s : CPU} (location : s.pc = base + 0x32#64)
    (k : Nat) (bound : k ≤ 32) (counter : s.reg 5#5 = BitVec.ofNat 64 k) :
    let out := runCode (exponentLoads.take 4) s
    out.reg 7 = exponentAddress base ∧ out.reg 6 = BitVec.ofNat 64 (64 - k) ∧
    out.reg 5 = s.reg 5 ∧ out.pc = base + 0x42#64 ∧ out.mem = s.mem := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, exponentLoads, scalar, exponentAddress, Op.step, location,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    BitVec.add_assoc, counter, zero, complement_word _ bound]

theorem literal_words (s : CPU) :
    let out := runCode (exponentLoads.drop 4) s
    out.reg 12 = s.mem.read64 (s.reg 7) ∧
    out.reg 13 = s.mem.read64 (s.reg 7 + 8#64) ∧
    out.reg 14 = s.mem.read64 (s.reg 7 + 16#64) ∧
    out.reg 15 = s.mem.read64 (s.reg 7 + 24#64) ∧
    out.reg 5 = s.reg 5 ∧ out.reg 6 = s.reg 6 ∧ out.mem = s.mem ∧ out.pc = s.pc + 16#64 := by
  simp (config := {decide := true}) [exponentLoads, runCode, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Width.load, Arm64.Memory.readSized, BitVec.add_assoc]

theorem one_address {base : Addr} {s : CPU} (location : s.pc = base + 0x98#64) :
    let out := runCode oneStart s
    out.reg 29 = oneAddress base ∧ out.reg 30 = s.reg 9 ∧ out.reg 7 = 4#64 ∧
      out.pc = base + 0xa8#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [oneStart, runCode, move, Op.step, scalar, oneAddress, location,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    BitVec.add_assoc]

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
