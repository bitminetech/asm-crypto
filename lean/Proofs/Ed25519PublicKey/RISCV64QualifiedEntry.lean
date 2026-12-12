import Models.Ed25519PublicKeyEntryImage
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64

def entryImage := EntryImage.RISCV64.instructions
def saveImage := entryImage.take 14
def expandImage := (entryImage.drop 14).take 4
def mulImage := (entryImage.drop 18).take 5
def encodeImage := (entryImage.drop 23).take 3
def returnImage := entryImage.drop 26

def save := callerEnter 192

def expandCode : List Op :=
  [scalar (.add 8 0 11) 2, scalar (.addi 0 0 0#64) 2, scalar (.add 11 0 2) 2,
    .core (.core (.jal 1#5 846#64))]

def mulCode : List Op :=
  [scalar (.add 10 0 2) 2, scalar (.auipc 11 8192#64) 4, scalar (.addi 11 11 (-0x6f8#64)) 4,
    scalar (.addi 12 2 64#64) 2, .core (.core (.jal 1#5 2702#64))]

def encodeCode : List Op :=
  [scalar (.add 11 0 8) 2, scalar (.addi 10 2 64#64) 2, .core (.core (.jal 1#5 3894#64))]

def returnCode : List Op := scalar (.addi 10 0 0#64) 2 :: callerLeave 192

theorem entry_decodes :
    saveImage.mapM decodeChunk = some save ∧
    expandImage.mapM decodeChunk = some expandCode ∧
    mulImage.mapM decodeChunk = some mulCode ∧
    encodeImage.mapM decodeChunk = some encodeCode ∧
    returnImage.mapM decodeChunk = some returnCode := by decide +kernel


theorem expandArguments (s : CPU) :
    let out := execute expandCode s
    out.reg 10#5 = s.reg 10#5 ∧ out.reg 11#5 = s.reg 2#5 ∧
      out.reg 8#5 = s.reg 11#5 ∧ out.pc = s.pc + 852#64 ∧
      out.reg 1#5 = s.pc + 10#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [execute, expandCode, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem multiplyArguments (s : CPU) :
    let out := execute mulCode s
    out.reg 10#5 = s.reg 2#5 ∧ out.reg 11#5 = s.pc + 6410#64 ∧
      out.reg 12#5 = s.reg 2#5 + 64#64 ∧ out.pc = s.pc + 2714#64 ∧
      out.reg 1#5 = s.pc + 16#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [execute, mulCode, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

theorem encodeArguments (s : CPU) :
    let out := execute encodeCode s
    out.reg 10#5 = s.reg 2#5 + 64#64 ∧ out.reg 11#5 = s.reg 8#5 ∧
      out.pc = s.pc + 3898#64 ∧ out.reg 1#5 = s.pc + 8#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [execute, encodeCode, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
