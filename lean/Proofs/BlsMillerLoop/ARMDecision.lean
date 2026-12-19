import Proofs.BlsMillerLoop.ARMDoublingPass
import Proofs.BlsMillerLoop.ARMControl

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
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def decision (s : Arm64.State) := runDecoded [testBit,skip] s
def decisionEvents (s : Arm64.State) := decodedEvents [testBit,skip] s
def optionPC (i : Nat) : Nat := if bit i then passStart true else 620

theorem decision_size (s : Arm64.State) : (decisionEvents s).length = 2 := rfl

structure Decision (base : Word) (i : Nat) (s t : Arm64.State) : Prop where
  regs : Fixed s t
  idx : Index i t
  pc : t.pc = base + BitVec.ofNat 64 (optionPC i)
  stack : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status

theorem decision_checked :
    decodeAt program 528 = some testBit ∧ decodeAt program 532 = some skip := by decide +kernel

theorem decision_effect (pos : s.pc = base + 528#64) (idx : Index i s) (hi : i ≤ 62) :
    Decision base i s (decision s) := by
  have pc : (decision s).pc = base + BitVec.ofNat 64 (optionPC i) := by
    rw [decision,select_add s hi idx.parameter idx.idx,pos,BitVec.add_assoc]
    cases h : bit i <;> simp [optionPC,h,passStart]
  refine ⟨?_,?_,pc,?_,?_,?_⟩
  all_goals
    unfold decision
    rw [show runDecoded [testBit,skip] s = runDecoded [skip] (runDecoded [testBit] s) from rfl,
      shift_effect]
    simp only [runDecoded,skip,Arm64.execInstWithSvc]
    split
    all_goals first | apply Fixed.mk | apply Index.mk | skip
    all_goals simp (config := {decide := true}) [Arm64.State.setPC,Arm64.State.advancePC,
      Arm64.State.readReg64,Arm64.State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
      ← idx.idx,← idx.parameter]

theorem decision_trace (s : Arm64.State) :
    decisionEvents s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
      ⟨s.pc+4#64,(decision s).pc,s.sp,(decision s).sp,[]⟩] := rfl

theorem decision_replay (h : Active base b k s) (pos : s.pc = base + 528#64)
    (g : Decision base i s (decision s)) : Path base s (decisionEvents s) (decision s) := by
  let t := execute testBit s
  have live : t.status = .Running := h.live
  have front := wrapper_step (offset := 528) pos (by decide) h.live h.placed
    decision_checked.1 (.pure (.variableShiftRight64 _ _ _)) live
  have next : t.pc = base + BitVec.ofNat 64 532 := by
    change s.pc + 4#64 = _
    rw [pos,BitVec.add_assoc];rfl
  have back := wrapper_step next (by decide) live (front.keeps_code h.placed)
    decision_checked.2 (.pure (.testBit _ _ _ _ _)) (g.live.trans h.live)
  exact front.append back

#print axioms decision_size
#print axioms decision_checked
#print axioms decision_effect
#print axioms decision_trace
#print axioms decision_replay

end Crypto.BlsMillerLoop.ARM64
