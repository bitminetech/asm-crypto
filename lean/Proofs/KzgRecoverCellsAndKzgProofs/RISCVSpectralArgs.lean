import Proofs.KzgRecoverCellsAndKzgProofs.RISCVSpectralOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 17000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
open Transforms (Step)
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins lift mov add)

def values (b : Step) (s : CPU) := match b with
  | .forward | .denominator => s.reg 24
  | _ => s.reg 26

def order (c : Context) := c.base + 1400#64

def table (b : Step) (s : CPU) := match b with
  | .forward => s.reg 20 + 524288#64
  | _ => s.reg 19

def direction (c : Context) (b : Step) :=
  c.base + (if b.inv then -22312#64 else -22320#64)

def Keep (b : Step) (s t : CPU) :=
  t.reg 2 = s.reg 2 ∧
  t.reg 9 = s.reg 9 ∧
  t.reg 18 = s.reg 18 ∧
  t.reg 19 = table b s ∧
  t.reg 20 = s.reg 20 ∧
  t.reg 21 = s.reg 21 ∧
  t.reg 22 = s.reg 22 ∧
  t.reg 23 = s.reg 23 ∧
  t.reg 24 = s.reg 24 ∧
  t.reg 25 = s.reg 25 ∧
  t.reg 26 = s.reg 26

def args (_c : Context) (b : Step) (s : CPU) := execute (code b) s

theorem setup (c : Context) (b : Step) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep b s t ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    t.reg 10 = values b s ∧
    t.reg 11 = order c ∧
    t.reg 12 = table b s ∧
    t.reg 13 = direction c b := by
  cases b <;> simp (config := {decide := true}) [Keep,args,execute,code,ins,lift,mov,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg,pc,offset,values,table,direction,order,call,BitVec.add_assoc]
  exact BitVec.add_comm _ _

theorem same_log (_c : Context) (b : Step) (s t : CPU)
    (pc : s.pc = t.pc) :
    observations (code b) s = observations (code b) t := by
  cases b <;> simp (config := {decide := true}) [observations,code,add,mov,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

#print axioms setup
#print axioms same_log
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
