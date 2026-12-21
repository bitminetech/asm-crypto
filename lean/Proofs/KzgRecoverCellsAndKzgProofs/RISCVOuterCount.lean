import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterReady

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
open Crypto.BlsXmd.RISCV64 (ins lift)

theorem count (s : CPU) :
    let t := run .count s
    Same s t ∧ t.mem = s.mem ∧ t.reg 19 = s.reg 19 ∧
    t.reg 25 = index s ∧ t.pc = s.pc + 2#64 := by
  simp (config := {decide := true}) [run,code,index,execute,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.reg,CPU.put,CPU.advance,Width.load]
  constructor <;> simp (config := {decide := true}) [main,bank,CPU.reg]

theorem count_trace (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    events .count s = events .count t := by
  simp [CPU.reg] at sp
  simp (config := {decide := true}) [events,code,observations,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,ins,lift,CPU.reg,pc,sp]

#print axioms count
#print axioms count_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
