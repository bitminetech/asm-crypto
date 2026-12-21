import Proofs.KzgRecoverCellsAndKzgProofs.RISCVParseSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows

open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift)

def gated (s : CPU) := {s with pc := s.pc +
    (if s.reg 10 = 0 then 4#64 else 932#64)}

theorem gate (s : CPU) : execute (code .result) s = gated s := by
  by_cases h : s.regs[10] = 0#64
  all_goals simp (config := {decide := true}) [execute,code,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Branch.taken,CPU.reg,CPU.advance,h,gated]

theorem gate_log (s : CPU) :
    observations (code .result) s = [[.fetch s.pc 4]] := rfl

#print axioms gate
#print axioms gate_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
