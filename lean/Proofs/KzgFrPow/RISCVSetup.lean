import Proofs.KzgFrPow.RISCVFrame
import Proofs.KzgFrInverse.RISCVCopy

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Kzg.FrInverse.RISCV64 (copyCounter)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def saveAndCopyCursors : List Op :=
  [scalar (.add 9#5 0#5 12#5) 2, scalar (.add 18#5 0#5 11#5) 2,
   scalar (.add 29#5 0#5 10#5) 2, scalar (.addi 30#5 2#5 32#64) 4, copyCounter]

def literalAndCopyCursors : List Op :=
  [scalar (.auipc 29#5 0x4000#64) 4, scalar (.addi 29#5 29#5 0x41e#64) 4,
   scalar (.addi 29#5 29#5 0x28#64) 4, scalar (.add 30#5 0#5 2#5) 2, copyCounter]

def initialBit : Op := scalar (.addi 19#5 0#5 255#64) 4

set_option maxRecDepth 8192 in
theorem setup_decode :
    [powerAt 0x1c, powerAt 0x1e, powerAt 0x20, powerAt 0x22, powerAt 0x26] =
      saveAndCopyCursors.map some ∧
    [powerAt 0x3a, powerAt 0x3e, powerAt 0x42, powerAt 0x46, powerAt 0x48] =
      literalAndCopyCursors.map some ∧ powerAt 0x5c = some initialBit := by
  decide +kernel

local macro "setup_effects" : tactic =>
  `(tactic| simp (config := {decide := true}) [run, saveAndCopyCursors, literalAndCopyCursors, copyCounter,
    initialBit, scalar, Crypto.Poly1305.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance,
    Crypto.RISCV64.reg_zero, Vector.set_set, BitVec.add_assoc, riscvOneOffset, *])

theorem input_copy_cursors (s : CPU) :
    let out := run saveAndCopyCursors s
    out.pc = s.pc + 12#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 12#5 ∧
      out.reg 18#5 = s.reg 11#5 ∧ out.reg 29#5 = s.reg 10#5 ∧ out.reg 30#5 = s.reg 2#5 + 32#64 ∧
      out.reg 7#5 = 4#64 ∧ out.mem = s.mem := by setup_effects

theorem literal_copy_cursors {base : Addr} (s : CPU) (pc : s.pc = base + 0x3a#64) :
    let out := run literalAndCopyCursors s
    out.pc = base + 0x4a#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.reg 18#5 = s.reg 18#5 ∧ out.reg 29#5 = base + BitVec.ofNat 64 riscvOneOffset ∧
      out.reg 30#5 = s.reg 2#5 ∧ out.reg 7#5 = 4#64 ∧ out.mem = s.mem := by setup_effects

theorem init_scan_index (s : CPU) :
    let out := initialBit.step s
    out.pc = s.pc + 4#64 ∧ out.reg 19#5 = 255#64 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.reg 18#5 = s.reg 18#5 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem := by setup_effects

end Crypto.Kzg.FrPow.RISCV64
