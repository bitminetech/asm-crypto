import Proofs.BlsMillerLoop.RISCVFragments
import Proofs.BlsMillerLoop.Counters
import Proofs.BlsFp12CyclotomicPow.RISCVCopy

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op scalar scalar_step execute)
open Crypto.RISCV64 (CPU Addr Instruction Branch Width reg_zero)

def shift : Op := .shiftRight 25 21 22
def mask : Op := scalar (.andi 25 25 1#64) 4
def branchAdd : Op := scalar (.branch .ne 25 0 (-98#64)) 4
def didAdd : Op := scalar (.branch .ne 25 0 16) 4

theorem mask_effect (s : CPU) {i : Nat} (hi : i ≤ 62)
    (x : s.reg 21 = parameter) (idx : s.reg 22 = BitVec.ofNat 64 i) :
    mask.step (shift.step s) =
      (((s.advance 4).put 25 (parameter >>> i)).advance 4).put 25 (if bit i then 1 else 0) := by
  have shifted : shift.step s = (s.advance 4).put 25 (parameter >>> i) := by
    change (s.advance 4).put 25 (s.reg 21 >>> ((s.reg 22).setWidth 6).toNat) = _
    rw [x,idx,shift_index hi]
  rw [shifted]
  let u := (s.advance 4).put 25 (parameter >>> i)
  change (u.advance 4).put 25 (u.reg 25 &&& 1#64) = _
  have h : u.reg 25 = parameter >>> i := by simp [u,CPU.reg,CPU.put]
  rw [h,parameter_shift hi];rfl

theorem select_add (s : CPU) {i : Nat} (hi : i ≤ 62) (dbl : s.reg 25#5 = 0#64)
    (x : s.reg 21 = parameter) (idx : s.reg 22 = BitVec.ofNat 64 i) :
    let t := execute testBit s
    t.pc = s.pc + (if bit i then -86#64 else 16#64) ∧
    t.reg 25 = (if bit i then 1 else 0) ∧ t.mem = s.mem := by
  have first : didAdd.step s = s.advance 4 := by
    simp [didAdd,scalar_step,Instruction.step,Branch.taken,dbl,show s.reg 0#5 = 0#64 from reg_zero s]
  change let t := branchAdd.step (mask.step (shift.step (didAdd.step s)))
         t.pc = _ ∧ t.reg 25 = _ ∧ t.mem = _
  rw [first,mask_effect (s.advance 4) hi x idx]
  cases h : bit i <;>
    simp (config := {decide := true}) [branchAdd,scalar_step,Instruction.step,Branch.taken,
      CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc]

theorem skip_add (s : CPU) (done : s.reg 25#5 = 1#64) :
    didAdd.step s = {s with pc := s.pc + 16#64} := by
  simp [didAdd,scalar_step,Instruction.step,Branch.taken,done,show s.reg 0#5 = 0#64 from reg_zero s]

#print axioms mask_effect
#print axioms select_add
#print axioms skip_add

end Crypto.BlsMillerLoop.RISCV64
