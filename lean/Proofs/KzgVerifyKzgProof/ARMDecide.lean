import Proofs.KzgVerifyKzgProof.ARMState

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyKzgProof.Image

variable {b : State}

open Crypto.BlsHashToG2Point.ARM64 (returned)
variable {fast : Bool}

variable {c : Phase}

open Wrapper (argPC returnPC tested failurePC)

theorem Resumed.localTest (h : Resumed l v base fast a s c) : c ≠ .verify := by
  rintro rfl
  exact h.parsed

theorem Resumed.dest (h : Resumed l v base fast a s c) :
    (tested c s).pc = base + BitVec.ofNat 64
      (if c.status v = 0 then argPC c.next else failurePC c) := by
  have active := h.localTest
  have value := h.parsed.status
  simp only [tested,h.pc,value,BitVec.add_assoc]
  split <;> cases c <;> first | contradiction | rfl

theorem Resumed.advance (h : Resumed l v base fast a s c) (good : c.status v = 0) :
    Before l v base fast a (tested c s) c.next := by
  have dest := h.dest
  rw [if_pos good] at dest
  obtain ⟨_,next⟩ | ⟨bad,_⟩ := h.parsed.advance h.step.room h.ready h.step.trail
  · have notFirst : decide (c.next = .commitment) = false := by cases c <;> decide
    refine ⟨dest,?_,?_,next⟩
    · rw [notFirst]
      exact ⟨h.regs.sp,h.regs.settings,h.regs.commitment,h.regs.z,h.regs.y,h.regs.proof,h.regs.valid,h.regs.work,h.regs.live⟩
    · exact ⟨h.step.room,h.step.trail,h.step.saved,⟨h.step.fixed.platform,h.step.fixed.vectors,h.step.fixed.scalar,h.step.fixed.fpsr,h.step.fixed.threadPointer⟩⟩
  · exact (bad (h.parsed.status.trans good)).elim

def Rejected (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : State) : Phase → Prop
  | .commitment => Closing l v base fast .commitment a s
  | .proof => Closing l v base fast .proof a s
  | .z | .y => Bypass l v base fast a s
  | .verify => False

theorem Resumed.reject (h : Resumed l v base fast a s c) (bad : c.status v ≠ 0) :
    Rejected l v base fast a (tested c s) c := by
  have dest := h.dest
  rw [if_neg bad] at dest
  have ne : (s.readReg64 .x0) ≠ 0 := h.parsed.status.symm ▸ bad
  obtain ⟨zero,_⟩ | ⟨_,answer⟩ := h.parsed.advance h.step.room h.ready h.step.trail
  · exact (ne zero).elim
  cases c with
  | verify => exact False.elim h.parsed
  | commitment | proof =>
    exact ⟨dest,h.regs.sp,h.step.saved,answer,h.regs.live,⟨h.step.fixed.platform,h.step.fixed.vectors,h.step.fixed.scalar,h.step.fixed.fpsr,h.step.fixed.threadPointer⟩⟩
  | z | y =>
    obtain ⟨_,_,zero,_⟩ | ⟨_,code⟩ := ScalarResult.outcome h.parsed
    · exact (ne zero).elim
    refine ⟨dest,h.regs.sp,h.step.saved,?_,h.regs.live,⟨h.step.fixed.platform,h.step.fixed.vectors,h.step.fixed.scalar,h.step.fixed.fpsr,h.step.fixed.threadPointer⟩⟩
    change Answer l v (stack a) (memory a) (memory s) (s.readReg64 .x0)
    rw [code]
    exact answer

#print axioms Resumed.localTest
#print axioms Resumed.dest
#print axioms Resumed.advance
#print axioms Resumed.reject

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
