import Proofs.Ed25519PointEncode.X86Ambient
import Proofs.Ed25519PublicKey.X86SharedCallerTrace

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (blockObservation seedCall seedCallAccess)
open Crypto.Ed25519.PublicKey.X86_64
  (observeScalarCode callerEnter_tracePublic callerReturn_tracePublic)

theorem blockObservation_eq_scalar (code : List Instr) (s : Cpu) :
    blockObservation code s = observeScalarCode code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    exact congrArg (List.cons (s.rip, i, (Crypto.BlsFpNeg.X86_64.localAccesses s i).getD [])) (ih (step i s))

structure SamePublic {base : Val} (c d : Invocation base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  input : (inputRegion c.cpu).base = (inputRegion d.cpu).base
  output : (outputRegion c.cpu).base = (outputRegion d.cpu).base
  returnAddress : c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) =
    d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)

theorem callSites {base : Val} {c d : Invocation base} {stage : FieldStage} {s t : Cpu}
    (a : FieldTail c stage s) (b : FieldTail d stage t) (same : SamePublic c d) :
    s.rip = t.rip ∧ s.regs.get .rsp = t.regs.get .rsp ∧ s.regs.get .rbp = t.regs.get .rbp :=
  ⟨a.pc.trans b.pc.symm, a.stack.trans ((congrArg (· - 152#64) same.stack).trans b.stack.symm),
    a.point.trans (same.input.trans b.point.symm)⟩

private def pureEvents : List Instr → Val → List Event
  | [], _ => []
  | i :: rest, pc => (pc, i, []) :: pureEvents rest (pc + BitVec.ofNat 64 i.len)

set_option maxRecDepth 12000 in
private theorem powerArgsObserved (s : Cpu) (live : s.ms = none) :
    blockObservation encodePowerArgs s = pureEvents encodePowerArgs s.rip := by
  simp (config := {decide := true}) [encodePowerArgs, encoderLea, encoderMov, pureEvents,
    blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Ea.addr, Ea.offset]

set_option maxRecDepth 12000 in
private theorem argsObserved (stage : FieldStage) (s : Cpu) (live : s.ms = none) :
    blockObservation stage.arguments s = pureEvents stage.arguments s.rip := by
  cases stage <;> simp (config := {decide := true}) [FieldStage.arguments, encodeXArgs, encodeYArgs,
    encodeFreezeXArgs, encodeFreezeYArgs, encoderLea, encoderMov, pureEvents,
    blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setRip, Cpu.setReg, Ea.addr, Ea.offset]

theorem prefixPaired {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    prefixEvents c.cpu = prefixEvents d.cpu := by
  have head : blockObservation encodeSave c.cpu = blockObservation encodeSave d.cpu := by
    rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
    exact callerEnter_tracePublic 104#64 4 (c.entry.trans d.entry.symm) same.stack c.live d.live
  unfold prefixEvents
  rw [head, powerArgsObserved _ (saved_layout c).2.1, powerArgsObserved _ (saved_layout d).2.1,
    (saved_layout c).1, (saved_layout d).1, powerPreparedSite c, powerPreparedSite d,
    seedCallAccess, seedCallAccess, powerArgumentStack c, powerArgumentStack d, same.stack]

theorem dispatchPaired {base : Val} {c d : Invocation base} {stage : FieldStage} {s t : Cpu}
    (a : FieldTail c stage s) (b : FieldTail d stage t) (same : SamePublic c d) :
    dispatchEvents stage s = dispatchEvents stage t := by
  have coords := callSites a b same
  unfold dispatchEvents
  rw [argsObserved stage s a.live, argsObserved stage t b.live, coords.1,
    stage.callSite a.pc a.live, stage.callSite b.pc b.live, seedCallAccess, seedCallAccess,
    (stage.argumentEffect s a.live).stack, (stage.argumentEffect t b.live).stack, coords.2.1]

private def finishEvents (pc sp dst : Val) : List Event :=
  [(pc, loadSign, [⟨false, sp, 8⟩]), (pc + 4#64, cutSign, []),
   (pc + 8#64, loadLocal .rdx 56, [⟨false, sp + 56#64, 8⟩]),
   (pc + 13#64, mergeSign, []), (pc + 16#64, storeOutput .rdx 24, [⟨true, dst + 24#64, 8⟩]),
   (pc + 20#64, loadLocal .rdx 32, [⟨false, sp + 32#64, 8⟩]),
   (pc + 25#64, storeOutput .rdx 0, [⟨true, dst, 8⟩]),
   (pc + 28#64, loadLocal .rdx 40, [⟨false, sp + 40#64, 8⟩]),
   (pc + 33#64, storeOutput .rdx 8, [⟨true, dst + 8#64, 8⟩]),
   (pc + 37#64, loadLocal .rdx 48, [⟨false, sp + 48#64, 8⟩]),
   (pc + 42#64, storeOutput .rdx 16, [⟨true, dst + 16#64, 8⟩])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5500000 in
theorem finishObserved (s : Cpu) (live : s.ms = none) :
    blockObservation encodeFinishCode s = finishEvents s.rip (s.regs.get .rsp) (s.regs.get .rbx) := by
  have shape : encodeFinishCode = [loadSign, cutSign, loadLocal .rdx 56, mergeSign,
    storeOutput .rdx 24, loadLocal .rdx 32, storeOutput .rdx 0, loadLocal .rdx 40,
    storeOutput .rdx 8, loadLocal .rdx 48, storeOutput .rdx 16] := rfl
  rw [shape]
  simp (config := {decide := true}) [finishEvents, loadSign, cutSign, mergeSign, loadLocal, storeOutput,
    blockObservation, Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem,
    Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Flags.shiftCount, Ea.addr, Ea.offset,
    Value.writeView, Value.trunc_q, Regs.get_set_ne, BitVec.add_assoc]

theorem finishPaired {base : Val} {c d : Invocation base} {s t : Cpu}
    (a : FinishTail c s) (b : FinishTail d t) (same : SamePublic c d) :
    blockObservation encodeFinishCode s = blockObservation encodeFinishCode t ∧
      blockObservation encodeRestore (encodedPointStored s) = blockObservation encodeRestore (encodedPointStored t) := by
  have pc := a.pc.trans b.pc.symm
  have sp := a.stack.trans ((congrArg (· - 152#64) same.stack).trans b.stack.symm)
  have dst := a.destination.trans (same.output.trans b.destination.symm)
  have sideA := finishState s a.live
  have sideB := finishState t b.live
  refine ⟨by rw [finishObserved s a.live, finishObserved t b.live, pc, sp, dst], ?_⟩
  rw [blockObservation_eq_scalar, blockObservation_eq_scalar]
  exact callerReturn_tracePublic 104#64 4
    (sideA.2.2.2.1.trans ((congrArg (· + 46#64) pc).trans sideB.2.2.2.1.symm))
    (sideA.1.trans (sp.trans sideB.1.symm)) sideA.2.2.2.2 sideB.2.2.2.2

end Crypto.Ed25519.PointEncode.X86_64
