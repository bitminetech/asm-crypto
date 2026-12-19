import Proofs.BlsMillerLoop.RISCVStartBits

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

def squareTest : Op := scalar (.addi 5 0 62) 4
def squareSkip : Op := scalar (.branch .eq 22 5 38) 4
def squareNext (i : Nat) := if i = 62 then 242 else 208
def squareGate (s : Crypto.RISCV64.CPU) := execute [squareTest,squareSkip] s
def gateEvents (s : Crypto.RISCV64.CPU) := observations [squareTest,squareSkip] s

theorem gate_checked :
    checkFragment 200 [squareTest,squareSkip] = true := by
  decide +kernel

theorem gate_length (s : Crypto.RISCV64.CPU) : (gateEvents s).length = 2 := rfl

structure Gate (base : Word) (i : Nat) (s t : Crypto.RISCV64.CPU) : Prop where
  kept : Carried s t
  stack : t.reg 2 = s.reg 2
  mem : t.mem = s.mem
  pc : t.pc = base + BitVec.ofNat 64 (squareNext i)



theorem gate_effect {s : Crypto.RISCV64.CPU} {base : Word} {i : Nat}
    (pc : s.pc = base + 200#64) (idx : Index i s) (hi : i ≤ 62) :
    Gate base i s (squareGate s) := by
  have index : s.reg 22#5 = BitVec.ofNat 64 i := idx.idx
  have equal : BitVec.ofNat 64 i = 62#64 ↔ i = 62 := by
    constructor
    · intro eq
      have h := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64)] at h
      exact h
    · intro eq;rw [eq]
  let t := (s.advance 4).put 5 62#64
  have val : t.reg 22#5 = s.reg 22#5 ∧ t.reg 5#5 = 62#64 := by simp [t,CPU.reg,CPU.put,CPU.advance]
  have eq : squareGate s =
      if i = 62 then {t with pc := t.pc + 38#64} else t.advance 4 := by
    change squareSkip.step (squareTest.step s) = _
    have start : squareTest.step s = t := by
      simp [squareTest,scalar_step,Instruction.step,t,show s.reg 0#5 = 0#64 from reg_zero s]
    rw [start]
    simp [squareSkip,scalar_step,Instruction.step,Branch.taken,val.1,val.2,index,equal]
  rw [eq]
  by_cases first : i = 62
  · rw [if_pos first]
    refine ⟨?_,?_,rfl,?_⟩
    all_goals first | apply Carried.mk | skip
    all_goals simp (config := {decide := true}) [t,CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc,squareNext,first]
  · rw [if_neg first]
    refine ⟨?_,?_,rfl,?_⟩
    all_goals first | apply Carried.mk | skip
    all_goals simp (config := {decide := true}) [t,CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc,squareNext,first]

#print axioms gate_checked
#print axioms gate_length
#print axioms gate_effect

end Crypto.BlsMillerLoop.RISCV64
