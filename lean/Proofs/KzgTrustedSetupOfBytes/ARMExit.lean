import Proofs.KzgTrustedSetupOfBytes.ARMReport
import Proofs.KzgTrustedSetupOfBytes.Answer
import Proofs.BlsCoreVerify.ARMExit
import Proofs.KzgTrustedSetupOfBytes.ARMScreen

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout v} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : State}

attribute [local irreducible] start prepared

variable {fast : Bool}

structure Ready {v : Input} (l : Layout v) (base : Address) (fast : Bool) (short : Route) (a s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.sp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  live : s.status = .Running
  fixed : BlsCoreVerify.ARM64.Stages.Fixed fast a s

theorem Entry.reject (p : Entry l base a) (bad : ¬Sized v) :
    Ready l base fast .invalid a (screen v a) := by
  have z := fixed v a
  have mem : (screen v a).mem = (start a).mem := by
    rw [z.mem]
    unfold prepared
    rfl
  have stk : (screen v a).sp = (stack a).body := by
    rw [z.stack]
    unfold prepared
    exact p.capture.stack
  refine ⟨?_,stk,?_,Answer.short (p.screen_frame.effect _) bad,?_,?_⟩
  · rw [p.screen_pc,if_neg bad]; rfl
  · unfold memory
    rw [mem]
    exact fun _ _ => rfl
  · rw [z.status]
    unfold prepared
    exact p.capture.live.trans p.regs.live
  · have vec : (screen v a).vregs = a.vregs := by
      rw [z.vectors]
      unfold prepared
      exact p.capture.vectors
    refine ⟨?_,BlsXmd.ARM64.vector_registers vec,fun _ => vec,?_,?_⟩
    · rw [z.platform]; unfold prepared; exact p.capture.platform
    · rw [z.fpsr]; unfold prepared; exact p.capture.fpsr
    · rw [z.threadPointer]; unfold prepared; exact p.capture.threadPointer

variable {short : Route}

theorem Ready.exit (p : Entry l base a) (h : Ready l base fast short a s) :
    Exit fast a (report short s) := by

  exact ⟨spill_valid p.inputs.room,h.sp,spill_kept p.inputs.room p.capture h.saved,
    p.aligned,h.live,fun i => h.answer.effect.access.reads _ _ (p.read i),h.fixed.platform,
    h.fixed.vectors,h.fixed.scalar,h.fixed.fpsr,h.fixed.threadPointer⟩

#print axioms Entry.reject
#print axioms Ready.exit

end Crypto.Kzg.TrustedSetupOfBytes.ARM64.Stages
