import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.BlsHashToG2Point.RISCVArguments

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.BlsHashToG2Point.RISCV64

open Crypto.RISCV64 (CPU Addr reg_zero)
open Crypto.AES128CTR.RISCV64 (Op DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def rootCheck (second : Bool) :=
  (code.drop (if second then 47 else 43)).take 1

def rootAdvance (second : Bool) (status : Addr) : Addr :=
  if status = 0 then 2 else (if second then 58 else 72)

theorem root_shape (second : Bool) : rootCheck second =
    [insn (.branch .ne 10 0 (if second then 58 else 72)) 2] := by
  cases second <;> decide +kernel

theorem root_data (second : Bool) (s : CPU) : DataGrants (rootCheck second) s := by
  apply DataGrants.no_memory
  cases second <;> decide +kernel

structure StatusRouted (second : Bool) (s t : CPU) : Prop where
  pc : t.pc = s.pc + rootAdvance second (s.reg 10#5)
  regs : ∀ r, t.reg r = s.reg r
  memory : t.mem = s.mem

theorem route_status (second : Bool) (s : CPU) : StatusRouted second s (execute (rootCheck second) s) := by
  rw [root_shape]
  cases second <;> constructor <;>
    simp (config := {decide := true}) [rootAdvance, execute, insn,
      Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken]
  all_goals split <;> simp_all [CPU.reg, CPU.advance]

#print axioms root_shape
#print axioms root_data
#print axioms route_status

end Crypto.BlsHashToG2Point.RISCV64
