import Proofs.KzgRecoverCellsAndKzgProofs.RISCVTransformOps

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins lift mov add)

def Keep (s t : CPU) :=
  t.reg 2 = s.reg 2 ∧
  t.reg 9 = s.reg 9 ∧
  t.reg 18 = s.reg 18 ∧
  t.reg 19 = s.reg 19 ∧
  t.reg 20 = s.reg 20 ∧
  t.reg 21 = s.reg 21 ∧
  t.reg 22 = s.reg 22 ∧
  t.reg 23 = s.reg 23 ∧
  t.reg 24 = s.reg 24

def order (c : Context) : Step → Address
  | .roots => c.base + (-11104#64)
  | .reverse => c.base + 1400#64
  | .reduced => c.base + (-11120#64)

def args (_c : Context) (b : Step) (s : CPU) := execute (code b) s

theorem setup (c : Context) (b : Step) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) :
    let t := args c b s
    Keep s t ∧ t.mem = s.mem ∧ t.pc = c.base + BitVec.ofNat 64 (call b).1 ∧
    t.reg 10 = (match b with | .roots | .reduced => order c b | .reverse => s.reg 26) ∧
    t.reg 11 = (match b with | .roots => s.reg 20 + 524288#64 | .reduced => s.reg 20 + 1572864#64 | .reverse => order c b) ∧
    (b = .reverse → t.reg 12 = order c b + 8#64) := by
  cases b <;> simp (config := {decide := true}) [Keep,args,execute,code,ins,lift,mov,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg,pc,offset,order,call,BitVec.add_assoc]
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
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
