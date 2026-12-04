import Proofs.BlsFpMul.RISCVExit
import Proofs.KzgFrMul.RISCVReturn
import Proofs.BlsFpNeg.ARM64Serial

namespace Crypto.BlsFpMul.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFpNeg (Words)
open Crypto.Kzg.FrMul.RISCV64 (ReturnFrame)
open Crypto.X25519.Add.RISCV64 (scalar)

def writeLimbs (m : Memory) (addr : Addr) (words : Words) : Memory :=
  Crypto.HMACSHA256.ARM64.writeWords m addr (nthWord words) 6

private theorem store_form : storeCode =
    [scalar (.store .double 5 10 0) 4, scalar (.store .double 6 10 8) 4,
      scalar (.store .double 7 10 16) 4, scalar (.store .double 28 10 24) 4,
      scalar (.store .double 29 10 32) 4, scalar (.store .double 30 10 40) 4] := by decide +kernel

structure StoredResult (s out : CPU) : Prop where
  memory : out.mem = writeLimbs s.mem (s.reg 10) (accumLimbs s)
  registers : out.regs = s.regs
  pc : out.pc = s.pc + 24#64

set_option maxRecDepth 12000 in
theorem store_effect (s : CPU) : StoredResult s (execute storeCode s) := by
  constructor
  · simp [store_form, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, writeLimbs, nthWord,
      Crypto.HMACSHA256.ARM64.writeWords, accumLimbs] <;> rfl
  · rfl
  · simp [store_form, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, BitVec.add_assoc]


theorem restore_effect (s : CPU) : ReturnFrame s (execute restoreCode s) := by
  have same : restoreCode = Crypto.Kzg.FrMul.RISCV64.restoreCode := by decide +kernel
  rw [same]
  exact Crypto.Kzg.FrMul.RISCV64.restore_effect s

end Crypto.BlsFpMul.RISCV64
