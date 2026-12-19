import Proofs.KzgVerifyImpl.RISCVSetupReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyImpl.RISCV64

open Crypto.KzgVerifyImpl.Image
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)


def writeOp : List Op := count
def writeOffset : Nat := 432
def writeNext : Nat := 438
def writeDest (s : CPU) : Addr := s.reg 20#5
def writtenValue : Addr := 2

theorem write_checked :
    checkFragment writeOffset writeOp = true := by
  decide +kernel

def updated (s : CPU) : CPU :=
  let t := s.put 5#5 2#64
  {t with pc := s.pc + (6#64), mem := s.mem.write64 (writeDest s) writtenValue}

theorem write_effect (s : CPU) :
    execute writeOp s = updated s := by
    simp (config := {decide := true}) [updated,writeOp,writeDest,writtenValue,count,
      execute,Op.step,Crypto.Kzg.VerifyImpl.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.reg,CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,BitVec.add_assoc]

#print axioms write_checked
#print axioms write_effect

end Crypto.Kzg.VerifyImpl.RISCV64
