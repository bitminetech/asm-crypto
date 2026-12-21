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

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift li add)

theorem init (s : CPU) :
    let t := move .init s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ index t = 0 ∧ t.pc = s.pc + 2#64 := by
  simp (config := {decide := true}) [move,code,FactorCall.Keep,index,execute,ins,lift,li,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance]

theorem args (s : CPU) :
    let t := move .args s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ index t = index s ∧ t.pc = s.pc + 20#64 ∧
    t.reg 14 = s.reg 24 + (index s <<< 5) ∧ t.reg 13 = s.reg 25 + (index s <<< 11) ∧
    t.reg 15 = 32#64 := by
  simp (config := {decide := true}) [move,code,FactorCall.Keep,index,execute,ins,lift,li,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

#print axioms init
#print axioms args
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Stride
