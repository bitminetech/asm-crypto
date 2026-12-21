import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointWrites

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows

open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift)

def raw (k : Rows) : BitVec 64 := if k = .cells then 10 else 5

def delta : Rows → BitVec 64
  | .commitments => 1128
  | .cells => 954
  | .proofs => 956

def gated (k : Rows) (s : CPU) := {s with pc := s.pc +
    (if s.reg 10 = 0 then 4#64 else delta k)}

theorem gate (k : Rows) (s : CPU) : execute (resultTest k) s = gated k s := by
  by_cases h : s.regs[10] = 0#64
  all_goals cases k <;> simp (config := {decide := true}) [execute,resultTest,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Branch.taken,CPU.reg,CPU.advance,h,gated,delta]

theorem gate_log (k : Rows) (s : CPU) :
    observations (resultTest k) s = [[.fetch s.pc 4]] := rfl

#print axioms gate
#print axioms gate_log
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Rows
