import Proofs.BlsFastAggregateVerifyCached.RISCVAdded
import Proofs.BlsAggregateKeys.RISCVMoveTrace

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64.Shift

open Crypto.Baseline (Address)
open Crypto.BlsFastAggregateVerifyCached.Image
open Crypto.BlsAggregateKeys.RISCV64 (copied Copied repeatWord transferTrace transfer_public copy_prefix transfer testLimit)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations execute)
open Crypto.Poly1305.RISCV64 (CodeGrants)
def copyStart := [scalar (.addi 12 2 144) 2,scalar (.add 13 0 2) 2,scalar (.addi 14 2 144) 2]
theorem vector_start (s : CPU) :
    let t := execute copyStart s
    t.reg 12 = s.reg 2 + 144#64 ∧ t.reg 13 = s.reg 2 ∧ t.reg 14 = s.reg 2 + 144#64 ∧
    t.reg 2 = s.reg 2 ∧ t.reg 18 = s.reg 18 ∧ t.reg 19 = s.reg 19 ∧ t.reg 20 = s.reg 20 ∧
    t.mem = s.mem ∧ t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [copyStart,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.sub_eq_add_neg]


def moving (s : CPU) := execute copyStart s
def moved (s : CPU) := copied (moving s) 18
def moveTrace (s : CPU) := observations copyStart s ++ transferTrace (moving s) 18

def Stable (s t : CPU) : Prop :=
  t.reg 9#5 = s.reg 9#5 ∧
  t.reg 18#5 = s.reg 18#5 ∧
  t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧
  t.reg 21#5 = s.reg 21#5 ∧
  t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧
  t.reg 24#5 = s.reg 24#5 ∧
  t.reg 3#5 = s.reg 3#5 ∧
  t.reg 4#5 = s.reg 4#5

theorem Stable.trans {s t u : CPU} (p : Stable s t) (q : Stable t u) : Stable s u := by
  rcases p with ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩
  rcases q with ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  exact ⟨b0.trans a0,
    b1.trans a1,
    b2.trans a2,
    b3.trans a3,
    b4.trans a4,
    b5.trans a5,
    b6.trans a6,
    b7.trans a7,
    b8.trans a8,
    b9.trans a9⟩

theorem start_stable (s : CPU) : Stable s (moving s) := by
  simp (config := {decide := true}) [moving,Stable,copyStart,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem cycle_stable (s : CPU) : Stable s (execute repeatWord s) := by
  have tail (u : CPU) : Stable u (execute testLimit u) := by
    simp only [Stable,CPU.reg,(BlsAggregateKeys.RISCV64.limit_effect u).1,and_self]
  apply Stable.trans (t := execute transfer s) _ (tail _)

  simp (config := {decide := true}) [Stable,transfer,CPU.write,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.sub_eq_add_neg]

theorem copy_stable (s : CPU) (n : Nat) (hn : n ≤ 18) :
    Stable s (copied (moving s) n) := by
  induction n with
  | zero => exact start_stable s
  | succ n ih => exact (ih (by omega)).trans (cycle_stable (copied (moving s) n))

#print axioms vector_start
#print axioms Stable.trans
#print axioms start_stable
#print axioms cycle_stable
#print axioms copy_stable

end Crypto.BlsFastAggregateVerifyCached.RISCV64.Shift
