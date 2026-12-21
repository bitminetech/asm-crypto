import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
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


open Crypto.RISCV64 (Instruction Width)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift li add)

theorem zero (s : CPU) :
    let t := run .zero s
    Same s t ∧ t.mem = s.mem.write64 (s.reg 2) 0 ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [run,code,execute,ins,lift,li,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,CPU.write,Width.store,BitVec.add_assoc]
  constructor <;> simp (config := {decide := true}) [main,bank,CPU.reg]

theorem zero_trace (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    events .zero s = events .zero t := by
  simp [CPU.reg] at sp
  simp (config := {decide := true}) [events,code,observations,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,ins,lift,li,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,pc,sp]

#print axioms zero
#print axioms zero_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
