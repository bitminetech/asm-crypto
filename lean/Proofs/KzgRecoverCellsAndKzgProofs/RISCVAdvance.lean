import Proofs.KzgRecoverCellsAndKzgProofs.RISCVBank
import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFront

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (code)
open Crypto.Kzg.BatchImages.RISCV64
open Crypto.BlsXmd.RISCV64 (ld ins lift)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.RISCV64 (Width Instruction)
def beginChecks (s : CPU) := execute (code .advance) s
def loadCount (s : CPU) := s.mem.read64 (s.reg 18 + 16)

theorem advance (s : CPU) :
    let t := beginChecks s
    t.pc = s.pc + 6#64 ∧
    bank t = {bank s with work := (bank s).work + 8} ∧
    t.reg 23 = loadCount s ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [beginChecks,code,bank,loadCount,execute,ld,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

#print axioms advance
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
