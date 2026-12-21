import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRowControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (add ins lift)

def input (s : CPU) := s.reg 19 + (s.reg 24 <<< 11)
def output (s : CPU) := s.reg 20 + (s.reg 24 <<< 11)

theorem arguments (s : CPU) :
    let t := execute (code .args) s
    t.reg 10 = input s ∧
    t.reg 11 = s.pc + (-11276#64) ∧
    t.reg 12 = output s ∧
    t.pc = s.pc + 20#64 ∧
    t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.reg 24 = s.reg 24 ∧
    bank t = bank s ∧ t.reg 23 = s.reg 23 := by
  simp (config := {decide := true}) [execute,code,bank,input,output,add,
    ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

#print axioms arguments
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
