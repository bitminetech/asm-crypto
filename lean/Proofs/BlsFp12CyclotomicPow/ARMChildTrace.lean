import Proofs.BlsFp12CyclotomicPow.ARMMultiplyRun
import Proofs.BlsFp12CyclotomicPow.ARMDispatch
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_pc)

theorem square_trace_agrees {base : Word} {c d : Invocation base} {beforeC beforeD s t : Arm64.State}
    {dispatchC dispatchD eventsC eventsD : List InstructionObservation}
    (same : SamePublic c.cpu d.cpu)
    (h : SquareDispatch c beforeC s dispatchC) (j : SquareDispatch d beforeD t dispatchD)
    (one : BlsFp12CyclotomicSquareStandard.ARM64.Invocation (squareBase base))
    (two : BlsFp12CyclotomicSquareStandard.ARM64.Invocation (squareBase base))
    (ctxOne : one.cpu = s) (ctxTwo : two.cpu = t)
    {outS outT : Arm64.State}
    (left : SquareTranscript base s outS eventsC)
    (right : SquareTranscript base t outT eventsD) :
    eventsC = eventsD := by
  have addr : (scratch c.cpu).base = (scratch d.cpu).base := by
    rw [scratch_base, scratch_base, same.stack]
  refine square_trace_unique (base := base) one two ?_ (ctxOne.symm ▸ h.link)
    (ctxOne.symm ▸ left.run) (ctxTwo.symm ▸ right.run) left.returns right.returns
  rw [ctxOne, ctxTwo]
  exact ⟨h.ready.stack.trans (addr.trans j.ready.stack.symm),
    h.ready.src.trans (same.result.trans j.ready.src.symm),
    h.ready.dst.trans (addr.trans j.ready.dst.symm),
    h.link.trans j.link.symm⟩

theorem multiply_trace_agrees {base : Word} {c d : Invocation base} {beforeC beforeD s t : Arm64.State}
    {dispatchC dispatchD eventsC eventsD : List InstructionObservation}
    (same : SamePublic c.cpu d.cpu)
    (h : MultiplyDispatch c beforeC s dispatchC) (j : MultiplyDispatch d beforeD t dispatchD)
    (one : BlsFp12MulStandard.ARM64.Invocation (multiplyBase base))
    (two : BlsFp12MulStandard.ARM64.Invocation (multiplyBase base))
    (ctxOne : one.cpu = s) (ctxTwo : two.cpu = t)
    {outS outT : Arm64.State}
    (left : MultiplyTranscript base s outS eventsC)
    (right : MultiplyTranscript base t outT eventsD) :
    eventsC = eventsD := by
  have addr : (scratch c.cpu).base = (scratch d.cpu).base := by
    rw [scratch_base, scratch_base, same.stack]
  refine multiply_trace_unique (base := base) one two ?_ (ctxOne.symm ▸ h.link)
    (ctxOne.symm ▸ left.run) (ctxTwo.symm ▸ right.run) left.returns right.returns
  rw [ctxOne, ctxTwo]
  exact ⟨h.ready.stack.trans (addr.trans j.ready.stack.symm),
    h.ready.left.trans (addr.trans j.ready.left.symm),
    h.ready.right.trans (same.input.trans j.ready.right.symm),
    h.ready.dst.trans (same.result.trans j.ready.dst.symm),
    h.link.trans j.link.symm⟩

open Crypto.HMACSHA256.ARM64 (decodedEvents)
private theorem square_args_trace (s : Arm64.State) :
    decodedEvents squareArgs s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩] := by
  simp [squareArgs, decodedEvents, instructionObservation, dataAccesses, Crypto.Poly1305.ARM64.addImm,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.advancePC, BitVec.add_assoc]

private theorem multiply_args_trace (s : Arm64.State) :
    decodedEvents multiplyArgs s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩] := by
  simp [multiplyArgs, squareArgs, decodedEvents, instructionObservation, dataAccesses,
    Crypto.Poly1305.ARM64.addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC, BitVec.add_assoc]

private theorem call_trace (s : Arm64.State) (delta : Word) :
    instructionObservation (.bl delta) s = ⟨s.pc, s.pc + delta, s.sp, s.sp, []⟩ := rfl

theorem square_dispatch_public {base : Word} {c d : Invocation base} {s t outS outT : Arm64.State}
    {a b : List InstructionObservation} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : SquareDispatch c s outS a) (right : SquareDispatch d t outT b) :
    a = b := by
  rw [left.observation, right.observation, square_args_trace, square_args_trace, squareCall,
    call_trace, call_trace, square_args_effect, square_args_effect]
  exact congrArg₂ List.append (by rw [pc, sp]) (by simp [Arm64.State.setPC, Arm64.State.writeReg64, pc, sp])

theorem multiply_dispatch_public {base : Word} {c d : Invocation base} {s t outS outT : Arm64.State}
    {a b : List InstructionObservation} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : MultiplyDispatch c s outS a) (right : MultiplyDispatch d t outT b) :
    a = b := by
  rw [left.observation, right.observation, multiply_args_trace, multiply_args_trace, multiplyCall,
    call_trace, call_trace, multiply_args_effect, multiply_args_effect]
  exact congrArg₂ List.append (by rw [pc, sp]) (by simp [Arm64.State.setPC, Arm64.State.writeReg64, pc, sp])

end Crypto.BlsFp12CyclotomicPow.ARM64
