import Proofs.KzgVerifyCellKzgProofBatch.RISCVPowerOps

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift)

def checkedStatus (s : CPU) := execute (code .status) s
def checkedCount (s : CPU) := execute (code .empty) s

theorem status_effect (s : CPU) (ok : s.reg 10 = 0) :
    Arrays.Keep s (checkedStatus s) ∧ (checkedStatus s).mem = s.mem ∧
    (checkedStatus s).pc = s.pc + 4#64 := by
  simp [CPU.reg] at ok
  simp (config := {decide := true}) [checkedStatus,code,execute,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,CPU.reg,CPU.advance,ok,Arrays.Keep]

theorem count_effect (s : CPU) :
    Arrays.Keep s (checkedCount s) ∧ (checkedCount s).mem = s.mem ∧
    (checkedCount s).pc = s.pc + if s.reg 24 = 0 then 72#64 else 4#64 := by
  by_cases h : s.regs[24] = 0#64
  all_goals simp (config := {decide := true}) [checkedCount,code,execute,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,CPU.reg,CPU.advance,h,Arrays.Keep]

#print axioms status_effect
#print axioms count_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Powers
