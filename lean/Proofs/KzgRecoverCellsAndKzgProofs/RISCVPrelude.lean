import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPending

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (code)
open Crypto.Kzg.BatchImages.RISCV64
open BatchResult (required)
open Crypto.BlsXmd.RISCV64 (ld ins lift)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.RISCV64 (Width Instruction)
variable {l : Layout} {v : Input} {s t : CPU}

theorem advanceTrace (pc : s.pc = t.pc)
    (ptr : s.reg 18 = t.reg 18) :
    observations (code .advance) s = observations (code .advance) t := by
  simp (config := {decide := true}) [CPU.reg] at ptr
  simp (config := {decide := true}) [code,observations,ld,ins,lift,Op.step,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,ptr]

attribute [local irreducible] guarded

def prelude (s : CPU) := front s ++ observations (code .advance) (guarded s)

theorem Entry.prelude (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    prelude s = prelude t := by
  have pos : (guarded s).pc = (guarded t).pc := by rw [h.branch.1,g.branch.1,pc]
  have stk : stack s = stack t := by simp only [stack,sp]
  have eq : bank (guarded s) = bank (guarded t) := by rw [h.guardedArgs,g.guardedArgs,initial,initial,stk]
  exact congrArg₂ List.append (h.frontTrace g pc sp)
    (advanceTrace pos (congrArg Registers.indices eq))

#print axioms advanceTrace
#print axioms Entry.prelude
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance
