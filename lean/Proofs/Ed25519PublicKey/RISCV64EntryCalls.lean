import Models.Ed25519PublicKeyImage
import Proofs.SHA512Block.RISCV64FirstRoundCode

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Instruction)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.SHA512Block.RISCV64 (scalar)

private def copy (dst src : Reg) : Op := scalar (.add dst 0 src) 2
private def offset (dst src : Reg) (value : Addr) : Op := scalar (.addi dst src value) 2
private def direct (site target : Nat) : Op :=
  .core (.core (.jal 1#5 (BitVec.ofNat 64 target - BitVec.ofNat 64 site)))

def expandArgs : List Op := [copy 8 11, copy 11 10, copy 10 2]
def pointMulArgs : List Op :=
  [offset 10 2 64#64, copy 11 2, scalar (.auipc 12 0x2000#64) 4,
    scalar (.addi 12 12 (-0x70a#64)) 4]
def encodeArgs : List Op := [copy 10 8, offset 11 2 64#64]

def publicKeyBody : List Op :=
  expandArgs ++ [direct 0x22 0x370] ++ pointMulArgs ++ [direct 0x32 0xab0] ++
    encodeArgs ++ [direct 0x3a 0xf60, offset 10 0 0#64]

set_option maxRecDepth 8192 in
theorem publicKeyBody_decodes :
    ((Ed25519PublicKeyImage.RISCV64.public_key.drop 14).take 13).mapM decodeChunk =
      some publicKeyBody := by decide +kernel

theorem expandArgs_effect (s : CPU) :
    let out := execute expandArgs s
    out.reg 8#5 = s.reg 11#5 ∧ out.reg 11#5 = s.reg 10#5 ∧ out.reg 10#5 = s.reg 2#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem ∧ out.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [expandArgs, execute, copy, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, BitVec.add_assoc, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

theorem pointMulArgs_effect (s : CPU) :
    let out := execute pointMulArgs s
    out.reg 10#5 = s.reg 2#5 + 64#64 ∧ out.reg 11#5 = s.reg 2#5 ∧
      out.reg 12#5 = s.pc + 0x18fa#64 ∧ out.reg 8#5 = s.reg 8#5 ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem ∧ out.pc = s.pc + 12#64 := by
  simp (config := {decide := true}) [pointMulArgs, execute, copy, offset, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, BitVec.add_assoc, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

theorem encodeArgs_effect (s : CPU) :
    let out := execute encodeArgs s
    out.reg 10#5 = s.reg 8#5 ∧ out.reg 11#5 = s.reg 2#5 + 64#64 ∧
      out.reg 8#5 = s.reg 8#5 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.mem = s.mem ∧
      out.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [encodeArgs, execute, copy, offset, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, BitVec.add_assoc, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]

end Crypto.Ed25519.PublicKey.RISCV64
