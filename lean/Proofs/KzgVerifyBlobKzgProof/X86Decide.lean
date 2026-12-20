import Proofs.KzgVerifyBlobKzgProof.X86State

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (argPC returnPC tested failurePC)

theorem Resumed.localTest (h : Resumed l v base a s c) : c ≠ .verify := by
  rintro rfl
  exact h.parsed

theorem Resumed.dest (h : Resumed l v base a s c) :
    (tested c s).rip = base + BitVec.ofNat 64
      (if c.status v = 0 then argPC c.next else failurePC c) := by
  have active := h.localTest
  have parsed : c ≠ .parse := by rintro rfl;exact h.parsed
  have value := h.parsed.status
  cases c <;> first | contradiction | (simp only [tested,h.pc,value,BitVec.add_assoc]; split <;> rfl)

theorem Resumed.advance (h : Resumed l v base a s c) (good : c.status v = 0) :
    Before l v base a (tested c s) c.next := by
  have dest := h.dest
  rw [if_pos good] at dest
  obtain ⟨_,next⟩ | ⟨bad,_⟩ := h.parsed.advance h.step.room h.ready h.step.trail
  · have notFirst : decide (c.next = .commitment) = false := by cases c <;> decide
    have point : c = .commitment ∨ c = .proof := by
      cases c with
      | parse | verify => exact False.elim h.parsed
      | _ => simp
    rcases point with rfl | rfl
    all_goals refine ⟨dest,?_,?_,next⟩
    · rw [notFirst]
      exact ⟨h.regs.sp,h.regs.settings,h.regs.blob,h.regs.commitment,h.regs.proof,h.regs.valid,h.regs.work,h.regs.live⟩
    · exact ⟨h.step.room,h.step.trail,h.step.saved⟩
    · rw [notFirst]
      exact ⟨h.regs.sp,h.regs.settings,h.regs.blob,h.regs.commitment,h.regs.proof,h.regs.valid,h.regs.work,h.regs.live⟩
    · exact ⟨h.step.room,h.step.trail,h.step.saved⟩
  · exact (bad (h.parsed.status.trans good)).elim

def Rejected (l : Layout) (v : Input) (base : Address) (a s : Cpu) : Phase → Prop
  | .commitment => Closing l v base .commitment a s
  | .proof => Closing l v base .proof a s
  | .parse | .verify => False

theorem Resumed.reject (h : Resumed l v base a s c) (bad : c.status v ≠ 0) :
    Rejected l v base a (tested c s) c := by
  have dest := h.dest
  rw [if_neg bad] at dest
  have ne : (s.regs.get .rax) ≠ 0 := h.parsed.status.symm ▸ bad
  obtain ⟨zero,_⟩ | ⟨_,answer⟩ := h.parsed.advance h.step.room h.ready h.step.trail
  · exact (ne zero).elim
  cases c with
  | parse | verify => exact False.elim h.parsed
  | commitment | proof =>
    exact ⟨dest,h.regs.sp,h.step.saved,answer,h.regs.live⟩

#print axioms Resumed.localTest
#print axioms Resumed.dest
#print axioms Resumed.advance
#print axioms Resumed.reject

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
