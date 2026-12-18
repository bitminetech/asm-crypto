import Proofs.BlsHashToG2Point.ARMLeave

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)

open Crypto.BlsXmd.ARM64 (Context domainRegion)
open Crypto.BlsXmd.ARM64 (Holds)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {l : Layout} {base top : BitVec 64} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst} {a b s t u v : Arm64.State} {e f : List InstructionObservation}

open Crypto.BlsXmd.ARM64 (Same)
open Crypto.ARM64.SHA (PreservedVectors)
open Crypto.BlsXmd.ARM64 (vector_registers)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister frameReturnEvents)
open Crypto.BlsXmd.ARM64 (ProfileABI)

structure Outcome (l : Layout) (c : Context) (a s : Arm64.State) : Prop where
  answer : Answer l s.mem (s.readReg64 .x0)
  frame : Footprint l (a.sp) 3008 a.mem s.mem (if s.readReg64 .x0 = 0#64 then .success else .failure)
  failure : l.work.Disjoint (BlsG2Double.pointRegion l.point) →
    s.readReg64 .x0 ≠ 0#64 → Same a.mem s.mem (BlsG2Double.pointRegion l.point)
  abi : ProfileABI c.image.fast a s
  returned : s.pc = a.readReg64 .lr
  live : s.status = .Running

theorem Exit.abi (h : Exit l base c top a s) (p : Initial base g msg dst a) :
    ProfileABI c.image.fast a (returned s) := by
  have stack : s.sp = a.sp - 96#64 := h.stack.trans p.topEq
  have saved : BlsXmd.ARM64.Saved a s := by
    refine ⟨stack,?_,?_,?_⟩
    · rw [Arm64.State.spAligned,stack,
        Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq p.aligned) (by decide)]
      decide
    · intro i
      rw [h.stack]
      exact h.frame.access.reads _ _ (p.restore i)
    · intro i
      rw [h.stack]
      exact h.saved_word p i
  have eq : returned s = Crypto.HMACSHA256.ARM64.restoreState s 96#64 :=
    Crypto.HMACSHA256.ARM64.return_code _ _ saved.aligned saved.readable
  rw [eq]
  exact saved.abi h.platform h.vectors h.scalar h.fpsr h.threadPointer

theorem Exit.outcome (h : Exit l base c top a s) (p : Initial base g msg dst a) :
    Outcome l c a (returned s) := by
  have out := h.returned_ok p
  refine ⟨?_,?_,?_,h.abi p,out.pc,out.live⟩
  · rw [out.memory,out.value];exact h.answer
  · rw [out.memory,out.value];exact h.frame
  · rw [out.memory,out.value];exact h.failure p

#print axioms Exit.abi
#print axioms Exit.outcome

end Crypto.BlsHashToG2Point.ARM64.Stages
