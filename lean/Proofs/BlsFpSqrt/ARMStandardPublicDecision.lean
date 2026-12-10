import Proofs.BlsFpSqrt.ARMStandardPublicCore
import Proofs.BlsFpSqrt.ARMTraceReplay
import Proofs.BlsG1Neg.ARM64Trace

namespace Crypto.BlsFpSqrt.ARM64.Standard

open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFpSqrt.ARM64
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public checkPublicFragment needsFlags)
open Crypto.Poly1305.ARM64 (Replay run_append)
open Crypto.ChaCha20.ARM64 (execute)

private theorem compare_layout :
    compare = compareHead ++ (pairInstructions 3 ++ compareEnd) := by decide +kernel

def pointers : List (BitVec 5) := [13#5, 14#5]

theorem comparison_public {base : Address} {s t : State} {a b : List InstructionObservation}
    (left : Replay (imageAt base .sqrt) s compare a (runDecoded compare s))
    (right : Replay (imageAt base .sqrt) t compare b (runDecoded compare t))
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (input : s.readReg64 .x20 = t.readReg64 .x20)
    (alignedS : s.spAligned = true) (alignedT : t.spAligned = true)
    (sl : ReadPairs s.mem (s.sp + 48#64) 3) (sr : ReadPairs s.mem (s.readReg64 .x20) 3)
    (tl : ReadPairs t.mem (t.sp + 48#64) 3) (tr : ReadPairs t.mem (t.readReg64 .x20) 3) :
    a = b ∧ (runDecoded compare s).pc = (runDecoded compare t).pc ∧
      (runDecoded compare s).sp = (runDecoded compare t).sp := by
  rw [compare_layout] at left right
  obtain ⟨earlyS, laterS, ae, setupS, restS⟩ := split_replay compareHead left
  obtain ⟨earlyT, laterT, be, setupT, restT⟩ := split_replay compareHead right
  have known : PublicRegisters [20#5] s t := by
    refine ⟨pc, sp, ?_⟩
    intro r member
    obtain rfl := List.mem_singleton.mp member
    exact input
  obtain ⟨starts, sameHead⟩ := replay_public setupS setupT known (by
    intro impossible
    have no : needsFlags compareHead = false := by decide +kernel
    rw [no] at impossible
    cases impossible) (by decide +kernel)
  have hS := comparison_start s alignedS
  have hT := comparison_start t alignedT
  have addresses : PublicRegisters pointers (runDecoded compareHead s) (runDecoded compareHead t) := by
    refine ⟨sameHead.pc, sameHead.stack, ?_⟩
    intro r member
    simp only [pointers, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change (comparisonStart s).readReg64 .x13 = (comparisonStart t).readReg64 .x13
      rw [hS.left, hT.left, sp]
    · change (comparisonStart s).readReg64 .x14 = (comparisonStart t).readReg64 .x14
      rw [hS.right, hT.right, input]
  obtain ⟨middleS, tailS, restEqS, repeatsS, endS⟩ := split_replay (pairInstructions 3) restS
  obtain ⟨middleT, tailT, restEqT, repeatsT, endT⟩ := split_replay (pairInstructions 3) restT
  have compareGrants (v : State) (aligned : v.spAligned = true)
      (left : ReadPairs v.mem (v.sp + 48#64) 3) (right : ReadPairs v.mem (v.readReg64 .x20) 3) :
      ReadPairs (comparisonStart v).mem ((comparisonStart v).readReg64 .x13) 3 ∧
      ReadPairs (comparisonStart v).mem ((comparisonStart v).readReg64 .x14) 3 := by
    have h := comparison_start v aligned
    rw [h.memory, h.left, h.right]
    exact ⟨left, right⟩
  have gs := compareGrants s alignedS sl sr
  have gt := compareGrants t alignedT tl tr
  have scan : middleS = middleT := by
    rw [Crypto.BlsG1Neg.ARM64.replay_observes repeatsS, Crypto.BlsG1Neg.ARM64.replay_observes repeatsT]
    change Crypto.HMACSHA256.ARM64.decodedEvents (pairInstructions 3) (comparisonStart s) =
      Crypto.HMACSHA256.ARM64.decodedEvents (pairInstructions 3) (comparisonStart t)
    have cursor13 : (comparisonStart s).readReg64 .x13 = (comparisonStart t).readReg64 .x13 :=
      addresses.values 13#5 (by decide)
    have cursor14 : (comparisonStart s).readReg64 .x14 = (comparisonStart t).readReg64 .x14 :=
      addresses.values 14#5 (by decide)
    have addressPC : (comparisonStart s).pc = (comparisonStart t).pc := addresses.pc
    have addressSP : (comparisonStart s).sp = (comparisonStart t).sp := addresses.stack
    rw [scan_events 3 _ gs.1 gs.2, scan_events 3 _ gt.1 gt.2, addressPC, addressSP, cursor13, cursor14]
  have ss := Crypto.BlsFpSqrt.ARM64.scan 3 (comparisonStart s) gs.1 gs.2
  have st := Crypto.BlsFpSqrt.ARM64.scan 3 (comparisonStart t) gt.1 gt.2
  have scanState : PublicRegisters [] (runDecoded (pairInstructions 3) (comparisonStart s))
      (runDecoded (pairInstructions 3) (comparisonStart t)) := by
    refine ⟨?_, ?_, fun i outside => (List.not_mem_nil outside).elim⟩
    · rw [ss.pc, st.pc]; exact congrArg (· + BitVec.ofNat 64 (24 * 3)) addresses.pc
    · rw [ss.stack, st.stack]; exact addresses.stack
  obtain ⟨compareTail, final⟩ := replay_public endS endT scanState (by
    intro impossible
    have no : needsFlags compareEnd = false := by decide +kernel
    rw [no] at impossible
    cases impossible) (by decide +kernel)
  exact ⟨by rw [ae, be, restEqS, restEqT, starts, scan, compareTail], final.pc, final.stack⟩

theorem decision_pair {base : Address} {c d : Invocation base} {x y s t : State}
    {a b : List InstructionObservation} (same : SamePublic c d)
    (squareS : Squared c x s) (squareT : Squared d y t)
    (choiceS : BodyResult c (chosen s)) (choiceT : BodyResult d (chosen t))
    (sl : ReadPairs s.mem (s.sp + 48#64) 3) (sr : ReadPairs s.mem (s.readReg64 .x20) 3)
    (tl : ReadPairs t.mem (t.sp + 48#64) 3) (tr : ReadPairs t.mem (t.readReg64 .x20) 3)
    (walkS : DecisionTrace (base := base) s a) (walkT : DecisionTrace (base := base) t b) : a = b := by
  obtain ⟨beforeS, linearS, traceS⟩ := walkS.observed
  obtain ⟨beforeT, linearT, traceT⟩ := walkT.observed
  have sameSP : s.sp = t.sp := squareS.stack.trans
    ((congrArg (· - 192#64) same.stack).trans squareT.stack.symm)
  obtain ⟨linear, pc, sp⟩ := comparison_public linearS linearT
    (squareS.pc.trans squareT.pc.symm) sameSP
    (squareS.retainedInput.trans (same.input.trans squareT.retainedInput.symm))
    (aligned_for_compare c squareS) (aligned_for_compare d squareT) sl sr tl tr
  have target : (chosen s).pc = (chosen t).pc := by rw [choiceS.pc, choiceT.pc, same.status]
  have after : (chosen s).sp = (chosen t).sp := choiceS.stack.trans
    ((congrArg (· - 192#64) same.stack).trans choiceT.stack.symm)
  have branch : instructionObservation (.bCond .NE 72#64) (runDecoded compare s) =
      instructionObservation (.bCond .NE 72#64) (runDecoded compare t) := by
    change (⟨(runDecoded compare s).pc, (execute (.bCond .NE 72#64) (runDecoded compare s)).pc,
      (runDecoded compare s).sp, (execute (.bCond .NE 72#64) (runDecoded compare s)).sp, []⟩ :
      InstructionObservation) = _
    change _ = (⟨(runDecoded compare t).pc, (execute (.bCond .NE 72#64) (runDecoded compare t)).pc,
      (runDecoded compare t).sp, (execute (.bCond .NE 72#64) (runDecoded compare t)).sp, []⟩ : InstructionObservation)
    rw [walkS.branchState, walkT.branchState, pc, target, sp, after]
  rw [traceS, traceT, linear, branch]

end Crypto.BlsFpSqrt.ARM64.Standard
