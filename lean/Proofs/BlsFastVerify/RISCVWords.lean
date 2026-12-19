import Proofs.BlsFastVerify.RISCVPrologue

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastVerify.RISCV64.Wrapper

open Crypto.BlsFastVerify.Image
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)


def writeOp : List Op := clear
def writeOffset : Nat := 38
def writeNext : Nat := 42
def writeDest (s : CPU) : Addr := s.reg 21#5
def writtenValue : Addr := 0

theorem write_checked :
    checkFragment (writeOffset) (writeOp) = true := by
  decide +kernel

def updated (s : CPU) : CPU :=
  {s with pc := s.pc + (4#64), mem := s.mem.write64 (writeDest s) (writtenValue)}

theorem write_effect (s : CPU) :
    execute (writeOp) s = updated s := by
  simp (config := {decide := true}) [updated,writeOp,writeDest,writtenValue,clear,
      execute,Op.step,Crypto.BlsFastVerify.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.reg,CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store]

#print axioms write_checked
#print axioms write_effect

end Crypto.BlsFastVerify.RISCV64.Wrapper
