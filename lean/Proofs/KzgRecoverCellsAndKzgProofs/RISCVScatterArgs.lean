import Proofs.KzgRecoverCellsAndKzgProofs.RISCVScatterLookup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Transform (Keep)
open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift li)

def args (s : CPU) := execute (code .args) s
def dest (s : CPU) := s.reg 26 + (s.reg 6 <<< 11)
def source (s : CPU) := s.reg 20 + (s.reg 24 <<< 11)

theorem args_effect (s : CPU) :
    let t := args s
    Keep s t ∧ t.reg 26 = s.reg 26 ∧ t.mem = s.mem ∧
    t.pc = s.pc + 18#64 ∧ t.reg 24 = s.reg 24 ∧
    t.reg 13 = dest s ∧ t.reg 14 = source s ∧
    t.reg 15 = 2048#64 := by
  simp (config := {decide := true}) [args,code,execute,Keep,dest,source,Op.step,ins,lift,li,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

theorem args_trace (s t : CPU)
    (pc : s.pc = t.pc) :
    observations (code .args) s = observations (code .args) t := by
  simp (config := {decide := true}) [code,observations,pc,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,li,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms args_effect
#print axioms args_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scatter
