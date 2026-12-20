import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSeedGate

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 52000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (Instruction)
open Crypto.BlsXmd.RISCV64 (ins lift mov add li)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64.Op (core)

def literal (base : Address) := base + 9360#64
def selectOps : List Op := [ins (.load .double 24 2 0) 2,ins (.auipc 29 8192),add 29 29 522,
  add 29 29 40,mov 30 24,li 7 4]
def cycleOps : List Op := [ins (.load .double 28 29 0),ins (.store .double 28 30 0),
  add 29 29 8 2,add 30 30 8 2,add 7 7 (-1#64) 2,ins (.branch .ne 7 0 (-14#64))]
def reset : List Op := [li 17 1,ins (.store .double 17 2 40) 2]

def fragments (p : Placement) :=
  Placed.checkFragment p 604 (selectOps.map core) &&
  Placed.checkFragment p 622 (cycleOps.map core) &&
  Placed.checkFragment p 640 (reset.map core)

theorem placed {p : Placement} (profile : p ∈ riscvShaCalls) :
    Placed.checkFragment p 604 (selectOps.map core) = true ∧
    Placed.checkFragment p 622 (cycleOps.map core) = true ∧
    Placed.checkFragment p 640 (reset.map core) = true := by
  have all : riscvShaCalls.all fragments = true := by decide +kernel
  have h := List.all_eq_true.mp all _ profile
  simpa only [fragments,Bool.and_eq_true, and_assoc] using h

theorem selected (s : CPU) (base : Address) (pc : s.pc = base + 604#64) :
    let t := execute selectOps s
    t.reg 29 = literal base ∧ t.reg 30 = s.mem.read64 (s.reg 2) ∧ t.reg 7 = 4#64 ∧
    t.pc = base + 622#64 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 := by
  simp (config := {decide := true}) [execute,selectOps,ins,lift,li,mov,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg,Crypto.RISCV64.Width.load,pc,literal,BitVec.add_assoc]

theorem reset_effect (s : CPU) :
    let t := execute reset s
    t.mem = s.mem.write64 (s.reg 2+40#64) 1#64 ∧ t.reg 2 = s.reg 2 ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [execute,reset,ins,lift,li,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.put,CPU.advance,CPU.reg,CPU.write,
    Crypto.RISCV64.Width.store,BitVec.add_assoc]

#print axioms placed
#print axioms selected
#print axioms reset_effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Seed
