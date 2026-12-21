import Proofs.KzgRecoverCellsAndKzgProofs.RISCVBlocks

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.RISCV64 (CPU Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsXmd.RISCV64 (ld mov ins lift)

theorem pointers (s : CPU) :
    let t := execute (code .pointers) s
    t.pc = s.pc + 18#64 ∧ t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 + s.mem.read64 (s.reg 18 + 8#64) ∧
    t.reg 19 = s.reg 19 + s.mem.read64 (s.reg 19 + 8#64) ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 22 = s.reg 22 ∧
    t.reg 23 = s.reg 23 ∧
    t.reg 24 = s.reg 24 ∧
    t.reg 10 = t.reg 18 ∧
    t.reg 11 = s.reg 18 + 16 := by
  simp (config := {decide := true}) [code,pointer,execute,ld,mov,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms pointers
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Blocks
