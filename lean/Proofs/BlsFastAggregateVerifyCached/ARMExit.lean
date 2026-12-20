import Proofs.BlsCoreVerify.ARMExit
import Proofs.BlsFastAggregateVerifyCached.ARMBegin
import Proofs.BlsFastAggregateVerifyCached.ARMReport
import Proofs.BlsFastAggregateVerifyCached.Answer

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsFastAggregateVerifyCached.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

attribute [local irreducible] start checked




variable {fast : Bool}

theorem gate_fixed (s : State) : BlsCoreVerify.ARM64.Stages.Fixed fast s (afterGate s) :=
  ⟨rfl,BlsXmd.ARM64.vector_registers rfl,fun _ => rfl,rfl,rfl⟩

theorem gate_status (s : State) : (afterGate s).status = s.status := rfl

theorem Entry.fixed (p : Entry l msg dst base a) :
    BlsCoreVerify.ARM64.Stages.Fixed fast a (checked a) := by
  unfold checked
  refine BlsCoreVerify.ARM64.Stages.Fixed.trans (s := start a) ?_ (gate_fixed (start a))
  exact ⟨p.capture.platform,BlsXmd.ARM64.vector_registers p.capture.vectors,fun _ => p.capture.vectors,
    p.capture.fpsr,p.capture.threadPointer⟩

theorem Entry.checked_stack (p : Entry l msg dst base a) :
    (checked a).sp = (stack a).body := by
  unfold checked
  exact p.capture.stack

theorem Entry.checked_live (p : Entry l msg dst base a) : (checked a).status = .Running := by
  unfold checked
  rw [gate_status,p.capture.live,p.regs.live]

structure Ready (l : Layout) (base : Address) (fast : Bool) (short : Bool) (a s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.sp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (Crypto.HMACSHA256.stackRegion (a.sp) 96)
  answer : Answer l (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  live : s.status = .Running
  fixed : BlsCoreVerify.ARM64.Stages.Fixed fast a s

theorem Entry.reject (p : Entry l msg dst base a) (bad : ¬l.fits) :
    Ready l base fast true a (checked a) := by
  refine ⟨p.small_pc bad,p.checked_stack,?_,p.frame_checked.short p.inputs bad,p.checked_live,p.fixed⟩
  rw [checked,after_memory]
  exact fun _ _ => rfl

variable {short : Bool}

theorem Ready.exit (p : Entry l msg dst base a) (h : Ready l base fast short a s) :
    Exit fast a (report short s) := by

  exact ⟨spill_valid p.inputs.room,h.sp,by
    have keep := h.saved
    unfold memory at keep
    rw [p.capture.memory] at keep
    exact keep,
    p.aligned,h.live,fun i => h.answer.effect.access.reads _ _ (p.read i),h.fixed.platform,
    h.fixed.vectors,h.fixed.scalar,h.fixed.fpsr,h.fixed.threadPointer⟩

#print axioms gate_fixed
#print axioms gate_status
#print axioms Entry.fixed
#print axioms Entry.checked_stack
#print axioms Entry.checked_live
#print axioms Entry.reject
#print axioms Ready.exit

end Crypto.BlsFastAggregateVerifyCached.ARM64.Stages
