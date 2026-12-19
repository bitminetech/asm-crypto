import Proofs.BlsMillerLoop.RISCVDoublingPass
import Proofs.BlsMillerLoop.RISCVControl

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def decision (s : Crypto.RISCV64.CPU) := execute testBit s
def decisionEvents (s : Crypto.RISCV64.CPU) := observations testBit s
def optionPC (i : Nat) : Nat := if bit i then passStart true else 346

theorem decision_size (s : Crypto.RISCV64.CPU) : (decisionEvents s).length = 4 := rfl

structure Decision (base : Word) (i : Nat) (s t : Crypto.RISCV64.CPU) : Prop where
  regs : Fixed s t
  idx : Index i t
  pc : t.pc = base + BitVec.ofNat 64 (optionPC i)
  stack : t.reg 2 = s.reg 2
  mem : t.mem = s.mem
  mode : Mode (bit i) t

theorem decision_checked : checkFragment 330 [didAdd] = true ∧
    checkFragment 334 [shift,mask,branchAdd] = true := by decide +kernel

theorem decision_first (mode : Mode false s) : didAdd.step s = s.advance 4 := by
  have dbl : s.reg 25#5 = 0#64 := mode
  simp [didAdd,scalar_step,Instruction.step,Branch.taken,dbl,show s.reg 0#5 = 0#64 from reg_zero s]

theorem decision_effect (pos : s.pc = start.pc + 330#64) (idx : Index i s) (hi : i ≤ 62)
    (mode : Mode false s) : Decision start.pc i s (decision s) := by
  obtain ⟨pc,sel,mem⟩ := select_add s hi mode idx.parameter idx.idx
  have next : (decision s).pc = start.pc + BitVec.ofNat 64 (optionPC i) := by
    rw [decision,pc,pos,BitVec.add_assoc]
    cases h : bit i <;> simp [optionPC,h,passStart]
  have shape : decision s =
      branchAdd.step ((((s.advance 4).advance 4).put 25 (parameter >>> i)).advance 4 |>.put 25 (if bit i then 1 else 0)) := by
    change branchAdd.step (mask.step (shift.step (didAdd.step s))) = _
    rw [decision_first mode,mask_effect (s.advance 4) hi idx.parameter idx.idx]
  refine ⟨?_,?_,next,?_,mem,?_⟩
  · rw [shape];simp only [branchAdd,scalar_step,Instruction.step]
    split <;> constructor <;> simp [Branch.taken,CPU.reg,CPU.advance,CPU.put]
  · rw [shape];simp only [branchAdd,scalar_step,Instruction.step]
    split <;> constructor <;> simp [Branch.taken,CPU.reg,CPU.advance,CPU.put,← idx.idx,← idx.parameter]
  · rw [shape];simp only [branchAdd,scalar_step,Instruction.step]
    split <;> simp [Branch.taken,CPU.reg,CPU.advance,CPU.put]
  · exact sel

theorem decision_replay (h : Active start b k s) (pos : s.pc = start.pc + 330#64)
    (mode : Mode false s) : Path start s (decisionEvents s) (decision s) := by
  have front := fragment_observations decision_checked.1 pos h.placed.wrapper ⟨rfl,trivial⟩
  have next : (execute [didAdd] s).pc = start.pc + BitVec.ofNat 64 334 := by
    change (didAdd.step s).pc = _
    rw [decision_first mode]
    simp [CPU.advance,pos,BitVec.add_assoc]
  have back := fragment_observations decision_checked.2 next
    (front.keeps_placement h.placed.wrapper) ⟨rfl,rfl,rfl,trivial⟩
  exact .wrapper (front.append back)

#print axioms decision_size
#print axioms decision_checked
#print axioms decision_first
#print axioms decision_effect
#print axioms decision_replay

end Crypto.BlsMillerLoop.RISCV64
