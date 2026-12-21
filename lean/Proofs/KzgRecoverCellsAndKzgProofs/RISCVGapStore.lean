import Proofs.KzgRecoverCellsAndKzgProofs.RISCVGapNext

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.RISCV64 (Instruction Width)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift add)

def dest (s : CPU) := (s.reg 8 <<< 3) + s.reg 27

theorem save (s : CPU) :
    let t := move .save s
    Stable s t ∧ t.mem = s.mem.write64 (dest s) (s.reg 13) ∧
    t.reg 13 = s.reg 13 ∧ t.reg 8 = s.reg 8 + 1 ∧
    t.pc = s.pc + 12#64 := by
  simp (config := {decide := true}) [move,Stable,bank,execute,CPU.write,Width.store,dest,code,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem save_trace (s t : CPU)
    (pc : s.pc = t.pc) (eq : dest s = dest t) :
    blockLog .save s = blockLog .save t := by
  simp [dest,CPU.reg] at eq
  simp (config := {decide := true}) [blockLog,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc,eq,code,add,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

#print axioms save
#print axioms save_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
