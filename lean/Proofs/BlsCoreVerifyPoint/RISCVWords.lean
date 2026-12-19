import Proofs.BlsCoreVerifyPoint.RISCVSubgroup

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)


def writeOp (header : Bool) : List Op := if header then pairArgs.take 2 else clear
def writeOffset (header : Bool) : Nat := if header then 202 else 38
def writeNext (header : Bool) : Nat := if header then 208 else 42
def writeDest (header : Bool) (s : CPU) : Addr := if header then s.reg 20#5 else s.reg 21#5
def writtenValue (header : Bool) : Addr := if header then 2 else 0

theorem write_checked (header : Bool) :
    checkFragment (writeOffset header) (writeOp header) = true := by
  cases header <;> decide +kernel

def updated (header : Bool) (s : CPU) : CPU :=
  let t := if header then s.put 5#5 2#64 else s
  {t with pc := s.pc + (if header then 6#64 else 4#64), mem := s.mem.write64 (writeDest header s) (writtenValue header)}

theorem write_effect (header : Bool) (s : CPU) :
    execute (writeOp header) s = updated header s := by
  cases header <;>
    simp (config := {decide := true}) [updated,writeOp,writeDest,writtenValue,clear,pairArgs,
      execute,Op.step,Crypto.BlsCoreVerifyPoint.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.reg,CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,BitVec.add_assoc]

#print axioms write_checked
#print axioms write_effect

end Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper
