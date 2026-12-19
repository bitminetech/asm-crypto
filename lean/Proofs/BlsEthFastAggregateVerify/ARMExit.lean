import Proofs.BlsEthFastAggregateVerify.ARMBridge

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsEthFastAggregateVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.child.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsEthFastAggregateVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.child.hash DST} {b : State}

attribute [local irreducible] start checked


attribute [local irreducible] launch

variable {fast : Bool}

theorem Entry.fixed (p : Entry l msg dst base a) :
    BlsCoreVerify.ARM64.Stages.Fixed fast a (checked a) := by
  unfold checked
  exact ⟨p.capture.platform,BlsXmd.ARM64.vector_registers p.capture.vectors,fun _ => p.capture.vectors,
    p.capture.fpsr,p.capture.threadPointer⟩

theorem Entry.screen_fixed (p : Entry l msg dst base a) :
    BlsCoreVerify.ARM64.Stages.Fixed fast a (screen a) :=
  (p.fixed (fast := fast)).trans ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

theorem jump_fixed (s : State) : BlsCoreVerify.ARM64.Stages.Fixed fast s (entered .core s) :=
  ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

theorem Entry.platform (p : Entry l msg dst base a) : BlsCoreVerify.ARM64.Stages.Fixed fast a (launch a) :=
  by unfold launch; exact (p.screen_fixed (fast := fast)).trans (jump_fixed (screen a))

structure Ready (l : Layout) (base : Address) (fast : Bool) (short : Route) (a s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.sp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  live : s.status = .Running
  fixed : BlsCoreVerify.ARM64.Stages.Fixed fast a s

theorem Entry.reject (p : Entry l msg dst base a) (bad : ¬l.fits) :
    Ready l base fast .insufficient a (checked a) := by
  refine ⟨p.small_pc bad,p.checked_stack,?_,p.frame_checked.short p.inputs bad,p.checked_regs.live,p.fixed⟩
  unfold checked
  exact fun _ _ => rfl

theorem Entry.accept (p : Entry l msg dst base a) (fit : l.verifies)
    (h : BlsFastVerify.ARM64.Stages.Outcome l.child fast (launch a) s) :
    Ready l base fast .worker a s := by
  have e := p.step fit
  have u := p.landing fit
  refine ⟨?_,?_,u.saved p.inputs h.effect,(p.sent fit).success p.inputs fit u.nested h.effect h.result,h.live,?_⟩
  · exact h.pc.trans e.link
  · exact h.abi.stack.trans (e.stack.trans p.screen_stack)
  · exact (p.platform (fast := fast)).trans ⟨congrFun h.abi.nonvolatile 0,h.abi.vectors,
      h.abi.scalar,h.abi.fpsr,h.abi.threadPointer⟩

variable {short : Route}

theorem Ready.exit (p : Entry l msg dst base a) (h : Ready l base fast short a s) :
    Exit fast a (report short s) := by

  exact ⟨spill_valid p.inputs.room,h.sp,spill_kept p.inputs.room p.capture h.saved,
    p.aligned,h.live,fun i => h.answer.effect.access.reads _ _ (p.read i),h.fixed.platform,
    h.fixed.vectors,h.fixed.scalar,h.fixed.fpsr,h.fixed.threadPointer⟩

#print axioms Entry.fixed
#print axioms Entry.screen_fixed
#print axioms jump_fixed
#print axioms Entry.platform
#print axioms Entry.reject
#print axioms Entry.accept
#print axioms Ready.exit

end Crypto.BlsEthFastAggregateVerify.ARM64.Stages
