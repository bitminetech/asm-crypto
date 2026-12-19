import Proofs.BlsMillerLoop.ARMStartBits

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)

def squareTest : Instr := .addSubImm .W64 .SUBS .xzr .x24 62 false
def squareSkip : Instr := .bCond .EQ 40
def squareNext (i : Nat) := if i = 62 then 448 else 412
def squareGate (s : Arm64.State) := runDecoded [squareTest,squareSkip] s
def gateEvents (s : Arm64.State) := decodedEvents [squareTest,squareSkip] s

theorem gate_checked :
    checkStraightLine program 404 [squareTest] = true ∧ decodeAt program 408 = some squareSkip := by
  decide +kernel

theorem gate_length (s : Arm64.State) : (gateEvents s).length = 2 := rfl

structure Gate (base : Word) (i : Nat) (s t : Arm64.State) : Prop where
  kept : Carried s t
  stack : t.sp = s.sp
  mem : t.mem = s.mem
  pc : t.pc = base + BitVec.ofNat 64 (squareNext i)
  live : t.status = s.status


theorem gate_condition : ∀ i : Fin 63, Arm64.ConditionHolds .EQ
    (Arm64.AddWithCarry64 (BitVec.ofNat 64 i.val) (~~~(62#64)) true).2 = decide (i.val = 62) := by
  decide +kernel

theorem gate_effect {s : Arm64.State} {base : Word} {i : Nat}
    (pc : s.pc = base + 404#64) (idx : Index i s) (hi : i ≤ 62) :
    Gate base i s (squareGate s) := by
  let t := execute squareTest s
  have h : ConditionHolds .EQ t.pstate = decide (i = 62) := by
    change ConditionHolds .EQ (Arm64.AddWithCarry64 (s.readReg64 .x24) (~~~(62#64)) true).2 = _
    rw [show s.readReg64 .x24 = _ from idx.idx]
    exact gate_condition ⟨i,by omega⟩
  have next : t.pc = base + 408#64 := by
    change s.pc + 4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have eq : squareGate s =
      if ConditionHolds .EQ t.pstate then t.setPC (t.pc+40#64) else t.advancePC := rfl
  rw [eq,h]
  by_cases first : i = 62
  · rw [if_pos (decide_eq_true first)]
    refine ⟨by constructor <;> rfl,rfl,rfl,?_,rfl⟩
    change t.pc + 40#64 = _
    rw [next,BitVec.add_assoc,squareNext,if_pos first]
    rfl
  · rw [if_neg (by simp [first])]
    refine ⟨by constructor <;> rfl,rfl,rfl,?_,rfl⟩
    change t.pc + 4#64 = _
    rw [next,BitVec.add_assoc,squareNext,if_neg first]
    rfl

#print axioms gate_checked
#print axioms gate_length
#print axioms gate_condition
#print axioms gate_effect

end Crypto.BlsMillerLoop.ARM64
