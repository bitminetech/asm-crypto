import Proofs.KzgRecoverCellsAndKzgProofs.RISCVProductOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Products
open Crypto.Baseline (Address)
open Pointwise (Stage)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins lift mov add)

open FactorCall (Keep)

def index (s : CPU) := s.reg 27

def left (b : Stage) (s : CPU) := match b with
  | .times => s.reg 24 + (index s <<< 5)
  | .quotient => s.reg 26 + (index s <<< 5)

def right (b : Stage) (s : CPU) := match b with
  | .times => s.reg 26 + (index s <<< 5)
  | .quotient => s.reg 25 + (index s <<< 5)

def dest (s : CPU) := s.reg 20 + 1582144#64

def args (_c : Context) (b : Stage) (s : CPU) := execute (code b) s

theorem setup (c : Context) (b : Stage) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    t.reg 10 = left b s ∧
    t.reg 11 = right b s ∧
    t.reg 12 = dest s := by
  cases b <;> simp (config := {decide := true}) [Keep,left,right,dest,index,args,execute,code,ins,lift,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg,pc,offset,call,BitVec.add_assoc]

theorem same_log (_c : Context) (b : Stage) (s t : CPU)
    (pc : s.pc = t.pc) :
    observations (code b) s = observations (code b) t := by
  cases b <;> simp (config := {decide := true}) [observations,code,add,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Products
