import Proofs.BlsCoreVerify.RISCVRelease
import Proofs.BlsCoreVerify.RISCVArrival

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerify.RISCV64.Wrapper.Key

open Crypto.BlsCoreVerify.Image
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants scalar)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)


def statusOffset : Nat := 80

def rootCheck : List Op :=
  [insn (.branch .ne 10 0 126) 2]

def rootAdvance (status : Addr) : Addr :=
  if status = 0 then 2 else 126

theorem root_data (s : CPU) : DataGrants (rootCheck) s := by
  apply DataGrants.no_memory
  decide +kernel

structure StatusRouted (s t : CPU) : Prop where
  pc : t.pc = s.pc + rootAdvance (s.reg 10#5)
  regs : ∀ r, t.reg r = s.reg r
  memory : t.mem = s.mem

theorem route_status (s : CPU) : StatusRouted s (execute (rootCheck) s) := by
  constructor <;>
    simp (config := {decide := true}) [rootCheck,rootAdvance, execute, insn,
      Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken]
  all_goals split <;> simp_all [CPU.reg, CPU.advance]

theorem status_checked : checkFragment (statusOffset) (rootCheck) = true := by
  decide +kernel

theorem status_replay {base : Addr} (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset))
    (image : CodeLoadedAt base s) (entry : CodeGrants riscvInstructions base s) :
    Replay base s [[Access.fetch (base + BitVec.ofNat 64 (statusOffset)) 2]]
      (execute (rootCheck) s) := by
  have path := fragment_replay (status_checked) pc image entry (root_data _)
  have trace : observations (rootCheck) s = [[Access.fetch s.pc 2]] := by
    rfl
  rw [trace, pc] at path
  exact path

#print axioms root_data
#print axioms route_status
#print axioms status_checked
#print axioms status_replay

end Crypto.BlsCoreVerify.RISCV64.Wrapper.Key
