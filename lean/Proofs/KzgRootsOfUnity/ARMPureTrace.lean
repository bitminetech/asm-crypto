import Proofs.KzgRootsOfUnity.ARMCallSites
import Proofs.KzgRootsOfUnity.ARMEnterTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private def LinearObservation (op : Instr) : Prop :=
  ∀ s : State, instructionObservation op s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩

private theorem linear_events {code : List Instr} {s t : State}
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (linear : ∀ op ∈ code, LinearObservation op) :
    decodedEvents code s = decodedEvents code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons op rest ih =>
    have h := linear op (by simp)
    have after (u : State) :
        (execInstWithSvc noSyscalls op u).pc = u.pc + 4#64 ∧
          (execInstWithSvc noSyscalls op u).sp = u.sp :=
      ⟨congrArg InstructionObservation.nextPC (h u), congrArg InstructionObservation.nextSP (h u)⟩
    simp only [decodedEvents, List.cons.injEq]
    constructor
    · rw [h s, h t, pc, stack]
    · apply ih
      · rw [(after s).1, (after t).1, pc]
      · rw [(after s).2, (after t).2, stack]
      · intro i hi
        exact linear i (by simp [hi])

theorem order_events {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents orderCode s = decodedEvents orderCode t := by
  refine linear_events pc stack ?_
  intro op inside u
  simp only [orderCode, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with h | h | h | h <;> subst op <;> rfl

theorem exponent_shift_events {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents exponentShift s = decodedEvents exponentShift t := by
  refine linear_events pc stack ?_
  intro op inside u
  simp only [exponentShift, crossShift, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at inside
  rcases inside with h | h | h | h | h | h | h | h | h | h <;> subst op <;> rfl

theorem power_argument_events {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents preparePower s = decodedEvents preparePower t := by
  refine linear_events pc stack ?_
  intro op inside u
  simp only [preparePower, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with h | h | h <;> subst op <;> rfl

theorem generator_argument_events {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents prepareGenerator s = decodedEvents prepareGenerator t := by
  refine linear_events pc stack ?_
  intro op inside u
  simp only [prepareGenerator, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with h | h <;> subst op <;> rfl

theorem loop_argument_events {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents loopArguments s = decodedEvents loopArguments t := by
  refine linear_events pc stack ?_
  intro op inside u
  simp only [loopArguments, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with h | h | h <;> subst op <;> rfl

theorem latch_events {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) :
    decodedEvents [advanceIndex, loopJump] s = decodedEvents [advanceIndex, loopJump] t := by
  simp only [decodedEvents, List.cons.injEq, and_true]
  constructor
  · change (⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ : InstructionObservation) =
      ⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩
    rw [pc, stack]
  · change (⟨s.pc + 4#64, s.pc + 4#64 + (-28#64), s.sp, s.sp, []⟩ : InstructionObservation) =
      ⟨t.pc + 4#64, t.pc + 4#64 + (-28#64), t.sp, t.sp, []⟩
    rw [pc, stack]

end Crypto.Kzg.RootsOfUnity.ARM64
