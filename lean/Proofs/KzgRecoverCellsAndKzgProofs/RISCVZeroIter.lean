import Proofs.KzgRecoverCellsAndKzgProofs.RISCVZeroOps

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {site : Site} {c : Context} {s t : CPU} {q : Address} {n : Nat}

def tick (s : CPU) := execute iteration s
def ptr (s : CPU) := s.reg 13
def left (s : CPU) := s.reg 15

theorem effect (s : CPU) :
    Transform.Keep s (tick s) ∧ ((tick s).reg 26 = s.reg 26 ∧ (tick s).reg 25 = s.reg 25) ∧ (tick s).mem = s.mem.write64 (ptr s) 0 ∧
    ptr (tick s) = ptr s + 8#64 ∧ left (tick s) = left s - 8#64 ∧
    (tick s).pc = if left s - 8#64 = 0#64 then s.pc + 10#64 else s.pc := by
  by_cases endAt : s.regs[15] + 18446744073709551608#64 = 0#64
  all_goals simp (config := {decide := true}) [tick,iteration,execute,add,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Branch.taken,CPU.reg,CPU.put,CPU.write,Crypto.RISCV64.Width.store,
    CPU.advance,Transform.Keep,left,ptr,BitVec.add_assoc,BitVec.sub_eq_add_neg,endAt]

#print axioms effect
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
