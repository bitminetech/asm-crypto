import Proofs.KzgVerifyCellKzgProofBatch.TotalCopy
import Proofs.BlsG1Neg.CopyMemory
import Proofs.KzgVerifyCellKzgProofBatch.RISCVIntegrateAddSaved

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

attribute [local irreducible] total addEntry added

open Crypto.BlsG1Neg (copyRegion copiedMemory copied_words_memory)
open Crypto.RISCV64 (Instruction Width)
open Crypto.Poly1305.RISCV64 (execute Op)
open Crypto.BlsXmd.RISCV64 (ins lift mov)

def copied (s : CPU) := execute (code .copy) s

theorem copy_effect (s : CPU) :
    let t := copied s
    Arrays.Keep s t ∧ t.pc = s.pc + 24#64 ∧
    t.reg 25 = s.reg 25 ∧ t.reg 26 = s.reg 26 ∧ t.reg 27 = s.reg 27 ∧
    t.mem = copiedMemory 4 s.mem (s.reg 2 + 112#64) ((s.reg 27 <<< 5) + s.reg 26) := by
  simp (config := {decide := true}) [copied,Arrays.Keep,code,copiedMemory,
    execute,Op.step,ins,lift,mov,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,
    CPU.write,Width.store,BitVec.add_assoc]

theorem copy_trace (s t : CPU) (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) (index : s.reg 27 = t.reg 27) (base : s.reg 26 = t.reg 26) :
    observations (code .copy) s = observations (code .copy) t := by
  simp (config := {decide := true}) [code,observations,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,ins,lift,mov,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,
    CPU.write,Width.store,BitVec.add_assoc,pc]
  simp (config := {decide := true}) [CPU.reg] at sp index base
  simp only [sp,index,base,and_self]

#print axioms copy_effect
#print axioms copy_trace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Integrate
