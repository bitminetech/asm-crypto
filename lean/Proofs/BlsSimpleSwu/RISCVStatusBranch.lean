import Proofs.BlsSimpleSwu.RISCVCheckedFragments

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr reg_zero)
open Crypto.AES128CTR.RISCV64 (Op DataGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

def rootCheck (second : Bool) := if second then secondTest else firstTest
def rootAdvance (second : Bool) (status : Addr) : Addr :=
  if status = 0 then (if second then 2 else 30) else (if second then 124 else 2)

theorem root_shape (second : Bool) : rootCheck second =
    [insn (.branch (if second then .ne else .eq) 10 0 (if second then 124 else 30)) 2] := by
  cases second <;> decide +kernel

theorem jump_decode : jump = [insn (.jump 68) 2] := by decide +kernel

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
#print axioms jump_decode
#print axioms root_data
#print axioms route_status

end Crypto.BlsSimpleSwu.RISCV64
