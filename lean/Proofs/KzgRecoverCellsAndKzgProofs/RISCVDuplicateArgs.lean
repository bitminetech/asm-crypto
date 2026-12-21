import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDuplicateCore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Duplicate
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

open Short (firstBuffer workBuffer coeffBlock Both)
open Arena (VectorAt)
variable {b : Block} {y : Pipeline.Block}

open Factors (main)
open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift mov)

def setup (b : Block) (s : CPU) := execute (code b) s
def events (b : Block) (s : CPU) := observations (code b) s

def out (b : Block) (s : CPU) :=
  match b with
  | .forward => s.reg 20 + 1048576#64
  | .shifted => s.reg 24

theorem setup_effect (c : Context) (b : Block) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := setup b s
    main t = main s ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (site b).loop ∧
    t.reg 19 = s.reg 19 ∧ t.reg 25 = s.reg 25 ∧ t.reg 24 = out b s ∧
    t.reg 14 = s.reg 25 ∧ t.reg 13 = out b s ∧ t.reg 15 = 262144#64 := by
  cases b <;> simp (config := {decide := true}) [setup,code,main,bank,execute,ins,lift,mov,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,
    CPU.put,CPU.advance,site,out,offset,Move.Site.loop,pc,BitVec.add_assoc]

theorem setup_trace (b : Block) (s t : CPU)
    (pc : s.pc = t.pc) : events b s = events b t := by
  cases b <;> simp (config := {decide := true}) [events,code,observations,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,ins,lift,mov,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.reg,CPU.put,CPU.advance,pc]

#print axioms setup_effect
#print axioms setup_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Duplicate
