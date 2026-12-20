import Proofs.KzgVerifyKzgProof.ARMClose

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

structure Bypass (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (Wrapper.epilogue .accepted)
  sp : s.sp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l v (stack a) (memory a) (memory s) (s.readReg64 .x0)
  live : s.status = .Running
  fixed : BlsCoreVerify.ARM64.Stages.Fixed fast a s

theorem Bypass.exit (p : Entry l v base a) (h : Bypass l v base fast a s) :
    Exit fast a s := by

  exact ⟨spill_valid p.inputs.room,h.sp,spill_kept p.inputs.room p.capture h.saved,
    p.aligned,h.live,fun i => h.answer.effect.access.reads _ _ (p.read i),h.fixed.platform,
    h.fixed.vectors,h.fixed.scalar,h.fixed.fpsr,h.fixed.threadPointer⟩

def unwind (s : State) := returned s

theorem Bypass.outcome (p : Entry l v base a) (h : Bypass l v base fast a s) :
    Outcome l v fast a (unwind s) := by

  have z := h.exit p
  have u := z.unwind
  refine ⟨z.abi,u.pc,u.live,?_⟩
  unfold memory unwind
  rw [u.value,u.memory]
  exact h.answer

theorem bypass_pair (p : Entry l v base a) (q : Entry l v base b)
    (h : Bypass l v base fast a s) (j : Bypass l v base fast b t)
    (link : a.readReg64 .lr = b.readReg64 .lr)
    (same : a.sp = b.sp) :
    ∃ e, List.length e = 7 ∧
      LinkedExecution (imageAt base) s e (unwind s) ∧ LinkedExecution (imageAt base) t e (unwind t) ∧
      Outcome l v fast a (unwind s) ∧ Outcome l v fast b (unwind t) := by
  have i := h.answer.effect
  have k := j.answer.effect
  have eq : s.sp = t.sp := by
    rw [h.sp,j.sp]
    simp only [stack,Stack.body,same]

  have left := Wrapper.release .accepted (h.exit p) h.pc (p.image _ i)
  have right := Wrapper.release .accepted (j.exit q) j.pc (q.image _ k)
  rw [h.pc,eq,link] at left
  rw [j.pc] at right
  exact ⟨_,rfl,left,right,h.outcome p,j.outcome q⟩

#print axioms Bypass.exit
#print axioms Bypass.outcome
#print axioms bypass_pair

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
