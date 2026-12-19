import Proofs.BlsCoreVerifyPoint.RISCVRelease
import Proofs.BlsCoreVerifyPoint.RISCVArrival

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)


def statusOffset (second : Bool) : Nat := if second then 130 else 52

def rootCheck (second : Bool) : List Op :=
  if second then [insn (.branch .ne 10 0 90) 2] else [insn (.branch .ne 10 0 168) 2]

def rootAdvance (second : Bool) (status : Addr) : Addr :=
  if second then (if status = 0 then 2 else 90) else (if status = 0 then 2 else 168)

theorem root_data (second : Bool) (s : CPU) : DataGrants (rootCheck second) s := by
  apply DataGrants.no_memory
  cases second <;> decide +kernel

structure StatusRouted (second : Bool) (s t : CPU) : Prop where
  pc : t.pc = s.pc + rootAdvance second (s.reg 10#5)
  regs : ∀ r, t.reg r = s.reg r
  memory : t.mem = s.mem

theorem route_status (second : Bool) (s : CPU) : StatusRouted second s (execute (rootCheck second) s) := by
  cases second <;> constructor <;>
    simp (config := {decide := true}) [rootCheck,rootAdvance, execute, insn,
      Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken]
  all_goals split <;> simp_all [CPU.reg, CPU.advance]

theorem status_checked (second : Bool) : checkFragment (statusOffset second) (rootCheck second) = true := by
  cases second <;> decide +kernel

theorem status_replay {base : Addr} (second : Bool) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset second))
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    Replay base s [[Access.fetch (base + BitVec.ofNat 64 (statusOffset second)) 2]]
      (execute (rootCheck second) s) := by
  have path := fragment_replay (status_checked second) pc image entry (root_data _ _)
  have trace : observations (rootCheck second) s = [[Access.fetch s.pc 2]] := by
    cases second <;> rfl
  rw [trace, pc] at path
  exact path

#print axioms root_data
#print axioms route_status
#print axioms status_checked
#print axioms status_replay

end Crypto.BlsCoreVerifyPoint.RISCV64.Wrapper
