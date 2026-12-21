import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPointPrepare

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

def Stable (s t : CPU) :=
  Factors.main t = Factors.main s ∧
  t.reg 19 = s.reg 19 ∧ t.reg 24 = s.reg 24 ∧ t.reg 25 = s.reg 25

theorem advance_effect (p : Stage) (s : CPU) :
    let t := move p .next s
    Stable s t ∧ t.mem = s.mem ∧
    t.reg 27 = s.reg 27 + 1 ∧
    t.pc = s.pc + (if (s.reg 27 + 1).toNat < 8192 then (-68#64) else 8#64) := by
  simp (config := {decide := true}) [move,Stable,Factors.main,bank,execute,code,br,add,li,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,BitVec.ult,CPU.advance,CPU.write,CPU.reg,CPU.put,BitVec.add_assoc]
  split <;> simp_all

theorem advance_trace (p : Stage) (s t : CPU) (pc : s.pc = t.pc) :
    observations (code p .next) s = observations (code p .next) t := by
  simp (config := {decide := true}) [observations,code,br,add,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,pc]

#print axioms advance_effect
#print axioms advance_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
