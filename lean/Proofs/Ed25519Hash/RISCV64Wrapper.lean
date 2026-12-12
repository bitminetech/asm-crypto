import Proofs.Ed25519Hash.RISCV64Decode
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64

def wrapperHeader : List Op :=
  [scalar (.add 8 0 13) 2, scalar (.add 9 0 12) 2,
    scalar (.load .double 12 11 0#64) 2,
    scalar (.addi 5 0 88#64) 4, scalar (.store .double 5 2 208#64) 2,
    scalar (.addi 5 0 24#64) 2, scalar (.store .double 5 2 216#64) 2,
    scalar (.store .double 12 2 224#64) 2, scalar (.addi 11 2 232#64) 2]

def copyBody : List Op :=
  [scalar (.load .double 5 10 0#64) 4, scalar (.store .double 5 11 0#64) 4,
    scalar (.addi 10 10 8#64) 2, scalar (.addi 11 11 8#64) 2,
    scalar (.addi 12 12 (-8#64)) 2, scalar (.branch .ne 12 0 (-14#64)) 2]

def initArgs : List Op := [scalar (.add 10 0 2) 2]
def prefixArgs : List Op := initArgs ++ [scalar (.addi 11 2 208#64) 2]
def messageArgs : List Op := initArgs ++ [scalar (.add 11 0 9) 2]
def finalArgs : List Op := initArgs ++ [scalar (.add 11 0 8) 2]

theorem wrapper_decodes :
    (unixImage.take 14).mapM decodeChunk = some (callerEnter 304) ∧
    ((unixImage.drop 14).take 9).mapM decodeChunk = some wrapperHeader ∧
    ((unixImage.drop 23).take 6).mapM decodeChunk = some copyBody ∧
    ((unixImage.drop 29).take 1).mapM decodeChunk = some initArgs ∧
    ((unixImage.drop 31).take 2).mapM decodeChunk = some prefixArgs ∧
    ((unixImage.drop 34).take 2).mapM decodeChunk = some messageArgs ∧
    ((unixImage.drop 37).take 2).mapM decodeChunk = some finalArgs ∧
    (unixImage.drop 40).mapM decodeChunk = some (callerLeave 304) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem header_effect (s : CPU) :
    let out := execute wrapperHeader s
    let sp := s.reg 2#5
    let length := s.mem.read64 (s.reg 11#5)
    out.pc = s.pc + 20#64 ∧ out.reg 2#5 = sp ∧ out.reg 10#5 = s.reg 10#5 ∧
      out.reg 12#5 = length ∧ out.reg 11#5 = sp + 232#64 ∧
      out.reg 8#5 = s.reg 13#5 ∧ out.reg 9#5 = s.reg 12#5 ∧
      out.mem = ((s.mem.write64 (sp + 208#64) 88#64).write64 (sp + 216#64) 24#64).write64
        (sp + 224#64) length := by
  simp (config := {decide := true}) [wrapperHeader, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, BitVec.add_assoc]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem copyWord_effect (s : CPU) :
    let out := execute copyBody s
    out.pc = (if s.reg 12#5 = 8#64 then s.pc + 16#64 else s.pc) ∧
      out.reg 2#5 = s.reg 2#5 ∧ out.reg 10#5 = s.reg 10#5 + 8#64 ∧
      out.reg 11#5 = s.reg 11#5 + 8#64 ∧ out.reg 12#5 = s.reg 12#5 - 8#64 ∧
      out.reg 8#5 = s.reg 8#5 ∧ out.reg 9#5 = s.reg 9#5 ∧
      out.mem = s.mem.write64 (s.reg 11#5) (s.mem.read64 (s.reg 10#5)) := by
  have test : s.reg 12#5 + (-8#64) = 0#64 ↔ s.reg 12#5 = 8#64 := by bv_omega
  change s.regs[12] + 18446744073709551608#64 = 0#64 ↔ s.regs[12] = 8#64 at test
  by_cases done : s.regs[12] = 8#64 <;>
    simp (config := {decide := true}) [copyBody, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write,
      Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, BitVec.add_assoc,
      Crypto.RISCV64.Branch.taken, BitVec.sub_eq_add_neg, test, done]

end Crypto.Ed25519.Hash.RISCV64
