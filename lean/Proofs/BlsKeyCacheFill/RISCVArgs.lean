import Proofs.BlsKeyCacheFill.RISCVTransfer

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

theorem validateArgs_bytes : validateArgs =
    [scalar (.add 10 0 25) 2, scalar (.add 11 0 2) 2] := by decide +kernel

theorem validateArgs_effect (s : CPU) :
    let t := execute validateArgs s
    t.reg 10#5 = s.reg 25#5 ∧
    t.reg 11#5 = s.reg 2#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 26#5 = s.reg 26#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [validateArgs_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

def storeStatus (v : Word) := [scalar (.addi 5 0 v) 2,scalar (.store .double 5 26 0) 4]

theorem store_bytes :
    branch = [scalar (.branch .ne 27 0 38) 4] ∧
    validEntry = storeStatus 1 ++ [scalar (.jump 8) 2] ∧
    invalidEntry = storeStatus 2 ∧
    iterate = [scalar (.addi 18 18 1) 2,scalar (.jump (-160)) 2] := by decide +kernel

end Crypto.BlsKeyCacheFill.RISCV64
