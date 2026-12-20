import Proofs.KzgVerifyKzgProof.ARMPrepare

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

open Wrapper (arguments argsLog callPC)

structure AtCall (l : Layout) (v : Input) (base : Address) (fast : Bool) (a s : State) (c : Phase) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (callPC c)
  regs : Registers l (stack a) s false
  step : Progress l v fast a s
  ready : Ready l v (memory s) c
  actual : parameters l c s

theorem Before.arrange (h : Before l v base fast a s c) :
    AtCall l v base fast a (arguments c s) c := by
  have mem : memory (arguments c s) = memory s := by cases c <;> rfl
  refine ⟨h.at_call,h.registers,?_,by rw [mem]; exact h.ready,h.parameters⟩
  refine ⟨h.step.room,by rw [mem];exact h.step.trail,by rw [mem];exact h.step.saved,?_⟩

  have z := h.step.fixed
  cases c <;> exact ⟨z.platform,z.vectors,z.scalar,z.fpsr,z.threadPointer⟩

theorem Before.args (p : Entry l v base a) (h : Before l v base fast a s c) :
    LinkedExecution (imageAt base) s (argsLog c s) (arguments c s) :=
  Wrapper.args_linked c s h.pc h.regs.live (p.image _ h.step.trail.toEffect)

theorem Before.args_pair (p : Entry l v base a) (q : Entry l v base b)
    (h : Before l v base fast a s c) (g : Before l v base fast b t c)
    (sp : a.sp = b.sp) :
    ∃ e, List.length e ≤ 5 ∧
      LinkedExecution (imageAt base) s e (arguments c s) ∧
      LinkedExecution (imageAt base) t e (arguments c t) := by
  have eq : argsLog c s = argsLog c t := by
    rw [argsLog,argsLog,h.pc,g.pc,h.regs.sp,g.regs.sp]
    simp only [stack,Stack.body,sp]
  refine ⟨_,?_,h.args p,by rw [eq];exact g.args q⟩
  cases c
  · exact (by decide : 3 ≤ 5)
  · exact (by decide : 2 ≤ 5)
  · exact (by decide : 2 ≤ 5)
  · exact (by decide : 2 ≤ 5)
  · exact (by decide : 4 ≤ 5)

#print axioms Before.arrange
#print axioms Before.args
#print axioms Before.args_pair

end Crypto.Kzg.VerifyKzgProof.ARM64.Stages
