import Proofs.KzgVerifyImpl.ARMEntry

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : State}

variable {fast : Bool}

structure Fixed (fast : Bool) (a s : State) : Prop where
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : Crypto.ARM64.SHA.PreservedVectors a s
  scalar : fast = false → s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0

theorem Fixed.trans (p : Fixed fast a s) (q : Fixed fast s t) : Fixed fast a t :=
  ⟨q.platform.trans p.platform,q.vectors.trans p.vectors,fun h => (q.scalar h).trans (p.scalar h),
    q.fpsr.trans p.fpsr,q.threadPointer.trans p.threadPointer⟩

theorem Fixed.of_full (p : BlsG2Uncompress.ARM64.Platform a s) : Fixed fast a s :=
  ⟨p.regs 18 (by decide),BlsXmd.ARM64.vector_registers p.vectors,fun _ => p.vectors,p.fpsr,p.threadPointer⟩

theorem AtExit.restore (p : Entry l arg base a) (h : AtExit l arg base a s)
    (fixed : Fixed fast a s) : Exit fast a s :=
  ⟨spill_valid p.space,h.1.regs.stack,spill_kept p.space p.capture h.1.trail,
    p.aligned,h.1.regs.live,fun i => (h.1.effect p).access.reads _ _ (p.read i),
    fixed.platform,fixed.vectors,fixed.scalar,fixed.fpsr,fixed.threadPointer⟩

structure Outcome (l : Layout) (arg : Input) (fast : Bool) (a s : State) : Prop where
  abi : BlsXmd.ARM64.ProfileABI fast a s
  pc : s.pc = a.readReg64 .lr
  live : s.status = .Running
  result : Result l (memory s) arg
  effect : Effect l (stack a) (memory a) (memory s)

theorem AtExit.outcome (p : Entry l arg base a) (h : AtExit l arg base a s)
    (z : Exit fast a s) : Outcome l arg fast a (returned s) := by
  have eq : memory (returned s) = memory s := by
    unfold memory
    rw [release_frame,z.unwind.memory]
  refine ⟨z.abi,?_,?_,by rw [eq];exact h.2,by rw [eq];exact h.1.effect p⟩
  · rw [release_frame,z.unwind.pc]
  · rw [release_frame,z.unwind.live]

theorem close_pair (p : Entry l arg base a) (q : Entry l arg base b)
    (h : AtExit l arg base a s) (j : AtExit l arg base b t)
    (fixed : Fixed fast a s) (other : Fixed fast b t)
    (link : a.readReg64 .lr = b.readReg64 .lr)
    (same : a.sp = b.sp) :
    ∃ e, List.length e = 7 ∧
      LinkedExecution (imageAt base) s e (returned s) ∧ LinkedExecution (imageAt base) t e (returned t) ∧
      Outcome l arg fast a (returned s) ∧ Outcome l arg fast b (returned t) := by
  have x := h.restore p fixed
  have y := j.restore q other
  have i := h.1.effect p
  have k := j.1.effect q
  have eq : s.sp = t.sp := by
    rw [h.1.regs.stack,j.1.regs.stack]
    simp only [stack,Stack.body,same]
  have left := release_linked x h.1.pc (p.image _ i)
  have right := release_linked y j.1.pc (q.image _ k)
  rw [h.1.pc.trans j.1.pc.symm,eq,link] at left
  exact ⟨_,rfl,left,right,h.outcome p x,j.outcome q y⟩

#print axioms Fixed.trans
#print axioms Fixed.of_full
#print axioms AtExit.restore
#print axioms AtExit.outcome
#print axioms close_pair

end Crypto.Kzg.VerifyImpl.ARM64.Stages
