import Proofs.KzgVerifyBlobKzgProof.ARMReport
import Proofs.KzgVerifyBlobKzgProof.Answer
import Proofs.BlsXmd.ARMHashPost
import Proofs.KzgVerifyBlobKzgProof.ARMInspect

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {v : Input} {l : Layout} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.KzgVerifyBlobKzgProof.Image

variable {b : State}

attribute [local irreducible] start

variable {fast : Bool}

structure Fixed (fast : Bool) (a s : State) : Prop where
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : Crypto.ARM64.SHA.PreservedVectors a s
  scalar : fast = false → s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0

theorem Fixed.trans {fast : Bool} (p : Fixed fast a s) (q : Fixed fast s t) : Fixed fast a t :=
  ⟨q.platform.trans p.platform,q.vectors.trans p.vectors,fun h => (q.scalar h).trans (p.scalar h),
    q.fpsr.trans p.fpsr,q.threadPointer.trans p.threadPointer⟩

structure Closing (l : Layout) (v : Input) (base : Address) (fast : Bool) (short : Route) (a s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (reportOffset short)
  sp : s.sp = (stack a).body
  saved : Unchanged (memory (start a)) (memory s) (stack a).localFrame
  answer : Answer l v (stack a) (memory a) (memory s) (BitVec.ofNat 64 short.toNat)
  live : s.status = .Running
  fixed : Fixed fast a s

theorem Entry.reject (p : Entry l v base a) (bad : v.capacity < required) :
    Closing l v base fast .tooSmall a (testedA a) := by

  have pc := p.first_pc
  rw [if_neg (Nat.not_le.mpr bad)] at pc

  have vec : (testedA a).vregs = a.vregs := p.capture.vectors
  exact ⟨pc,p.capture.stack,fun _ _ => rfl,p.effect.short bad,
    p.capture.live.trans p.regs.live,
    ⟨p.capture.platform,BlsXmd.ARM64.vector_registers vec,fun _ => vec,
      p.capture.fpsr,p.capture.threadPointer⟩⟩

variable {short : Route}

theorem Closing.exit (p : Entry l v base a) (h : Closing l v base fast short a s) :
    Exit fast a (report short s) := by

  exact ⟨spill_valid p.inputs.room,h.sp,spill_kept p.inputs.room p.capture h.saved,
    p.aligned,h.live,fun i => h.answer.effect.access.reads _ _ (p.read i),h.fixed.platform,
    h.fixed.vectors,h.fixed.scalar,h.fixed.fpsr,h.fixed.threadPointer⟩

#print axioms Entry.reject
#print axioms Fixed.trans
#print axioms Closing.exit

end Crypto.Kzg.VerifyBlobKzgProof.ARM64.Stages
