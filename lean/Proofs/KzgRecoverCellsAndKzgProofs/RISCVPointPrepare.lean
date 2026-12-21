import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPointOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)
open Crypto.RISCV64 (Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift li mov add br)

def move (p : Stage) (b : Block) (s : CPU) := execute (code p b) s
def events (p : Stage) (b : Block) (s : CPU) := observations (code p b) s

theorem prepared (p : Stage) (s : CPU) :
    let t := move p .prepare s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = s.pc + 22#64 ∧
    t.reg 29 = s.reg 20 + 1582144#64 ∧
    t.reg 30 = (s.reg 26) + (index s <<< 5) ∧ t.reg 7 = 4#64 := by
  simp (config := {decide := true}) [Keep,index,move,execute,code,ins,lift,mov,li,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg,BitVec.add_assoc]
  all_goals bv_omega

theorem prepare_trace (p : Stage) (s t : CPU) (pc : s.pc = t.pc) :
    events p .prepare s = events p .prepare t := by
  simp (config := {decide := true}) [events,observations,code,add,mov,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

#print axioms prepared
#print axioms prepare_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
