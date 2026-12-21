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
open Crypto.BlsXmd.RISCV64 (ins lift li add mov)

theorem seed (s : CPU) :
    let t := run .seed s
    main t = main s ∧ t.reg 8 = s.reg 8 ∧ t.reg 27 = s.reg 27 ∧ t.mem = s.mem ∧
    t.reg 24 = s.reg 20 + 1576960#64 ∧ t.reg 29 = s.pc + (-7210#64) ∧
    t.reg 30 = s.reg 20 + 1576960#64 ∧ t.reg 7 = 4#64 ∧ t.pc = s.pc + 24#64 := by
  simp (config := {decide := true}) [run,code,main,bank,execute,ins,lift,li,add,mov,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc]

theorem seed_trace (s t : CPU) (pc : s.pc = t.pc) :
    events .seed s = events .seed t := by
  simp (config := {decide := true}) [events,code,observations,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,ins,lift,add,li,mov,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,pc]

#print axioms seed
#print axioms seed_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
