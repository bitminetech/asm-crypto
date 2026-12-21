import Proofs.KzgRecoverCellsAndKzgProofs.RISCVStrideState

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Stride
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (full sparse target)
open Arena (VectorAt)

open Crypto.RISCV64 (Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift br add li)

theorem branch (s : CPU) :
    let t := move .test s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ index t = index s ∧
    t.pc = s.pc + (if (bound s).toNat < (index s).toNat then 44#64 else 4#64) := by
  simp (config := {decide := true}) [move,FactorCall.Keep,index,bound,code,execute,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,Branch.taken,BitVec.ult]
  split <;> simp_all

theorem advance (s : CPU) :
    let t := move .back s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ index t = index s + 1 ∧
    t.pc = s.pc + (-40#64) := by
  simp (config := {decide := true}) [move,FactorCall.Keep,index,code,execute,ins,lift,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

#print axioms branch
#print axioms advance
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Stride
