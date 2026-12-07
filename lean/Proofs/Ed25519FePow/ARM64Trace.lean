import Proofs.Ed25519FePow.ARM64Exit
import Proofs.Ed25519FePow.ARM64LoopTrace
import Proofs.Ed25519PublicKey.ARM64CallerReturnTrace

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.Ed25519.PublicKey.ARM64
  (LinkedReplay callerLeave_tracePublic fieldAt powerCopy_tracePublic powerCopy_nextPC powerOutput_stack)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (leave_caller)
open EthLib.Base.ByteOrder (ofLE)

def instructionBound : Nat := 255 * 8256 + 32

private theorem entry_trace {base : Word} (call : Invocation base) (start : Started base call.cpu) :
    LinkedReplay call.cpu
      (decodedEvents powerSave call.cpu ++ decodedEvents powerSetup (powerSaved call.cpu))
      (powerEntered call.cpu) := by
  have placed := entry_placement call
  have before := PowerPath.fragment power_decodes.1 (by simpa using call.entry) call.code placed.2
  have saved := fragment_observed power_decodes.1 (by simpa using call.entry) call.code placed.2
  have body := fragment_observed power_decodes.2.1 placed.1 (before.keepCode call.code) start.loop.live
  exact saved.append body

private theorem copy_observations {s t : State}
    (a : Crypto.Ed25519.PublicKey.ARM64.PowerCopyAccess s)
    (b : Crypto.Ed25519.PublicKey.ARM64.PowerCopyAccess t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dst : s.readReg64 .x19 = t.readReg64 .x19) :
    decodedEvents powerOutput s = decodedEvents powerOutput t := by
  let code := Crypto.Ed25519.PublicKey.ARM64.powerOutput
  let success : Instr := .moveWide .W64 .MOVZ .x0 0 0
  have shape : powerOutput = code ++ [success] := rfl
  have tailPC := (powerCopy_nextPC s a).trans ((congrArg (· + 16#64) pc).trans (powerCopy_nextPC t b).symm)
  have tailSP := (powerOutput_stack s).trans (sp.trans (powerOutput_stack t).symm)
  have event : ∀ u : State, instructionObservation success u = ⟨u.pc, u.pc + 4#64, u.sp, u.sp, []⟩ :=
    fun _ => rfl
  rw [shape, decodedEvents_append, decodedEvents_append, powerCopy_tracePublic a b pc sp dst]
  dsimp only [code]
  simp only [decodedEvents, event, tailPC, tailSP]

private theorem exit_trace {base : Word} {s : State} (placed : ExitPlacement base s)
    (ready : (powerReturned s).status = .Running) :
    LinkedReplay s (decodedEvents powerOutput s ++ decodedEvents powerRestore (powerCopied s))
      (powerReturned s) := by
  have copy := fragment_observed power_decodes.2.2.2.2.2.2.2.2.1 placed.pc placed.text placed.copyLive
  have ret := fragment_observed power_decodes.2.2.2.2.2.2.2.2.2 placed.copyPC placed.returnText ready
  exact copy.append ret

private theorem restored_link {base : Word} {s : State} (placed : ExitPlacement base s) :
    (powerReturned s).pc = (powerCopied s).mem.read64 ((powerCopied s).sp + 64#64 + 8#64) :=
  congrArg State.pc (leave_caller (powerCopied s) 64#12 placed.restoreAligned placed.restoreReadable)

private theorem exit_observations {base : Word} {s t : State} (a : ExitPlacement base s)
    (b : ExitPlacement base t) (sp : s.sp = t.sp) (dst : s.readReg64 .x19 = t.readReg64 .x19)
    (link : (powerReturned s).pc = (powerReturned t).pc) :
    decodedEvents powerOutput s ++ decodedEvents powerRestore (powerCopied s) =
      decodedEvents powerOutput t ++ decodedEvents powerRestore (powerCopied t) := by
  have write := copy_observations a.access b.access (a.pc.trans b.pc.symm) sp dst
  have copySP := (copy_effect s a.access).2.2.1.trans
    (sp.trans (copy_effect t b.access).2.2.1.symm)
  have ret := callerLeave_tracePublic 64 (a.copyPC.trans b.copyPC.symm) copySP a.restoreAligned
    b.restoreAligned a.restoreReadable b.restoreReadable ((restored_link a).symm.trans (link.trans (restored_link b)))
  exact congrArg₂ List.append write ret

attribute [local irreducible] powerLoop powerRound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem whole_trace {base : Word} {a b : Invocation base} (same : SamePublic a b)
    (fa : Finished base a.cpu) (fb : Finished base b.cpu) :
    ∃ events, LinkedReplay a.cpu events (powerReturned (powerFinished base a.cpu)) ∧
      LinkedReplay b.cpu events (powerReturned (powerFinished base b.cpu)) ∧ events.length ≤ instructionBound := by
  have sa := enter a
  have sb := enter b
  let ib := powerEntered b.cpu
  let exponentA := ofLE (fieldAt a.cpu (a.cpu.readReg64 .x1))
  let exponentB := ofLE (fieldAt b.cpu (b.cpu.readReg64 .x1))
  have ta := entered_loop_table a sa
  have exp : exponentA = exponentB := congrArg ofLE same.exponent
  have tb : ExponentTable (ib.readReg64 .x21) exponentA ib :=
    (congrArg (fun e => ExponentTable (ib.readReg64 .x21) e ib) exp).mpr (entered_loop_table b sb)
  have ga := entered_loop_apart a sa
  have gb := entered_loop_apart b sb
  have sp := sa.stack.trans ((congrArg (· - 160#64) same.stack).trans sb.stack.symm)
  have ep := sa.table.trans (same.exponentPointer.trans sb.table.symm)
  obtain ⟨loopEvents, walkedA, walkedB, budget⟩ := loop_trace sa.loop sb.loop sa.cursor sb.cursor ta tb ga gb sp ep 255 (by decide)
  have stateA := loop_cursor sa.loop sa.cursor ta ga 255 (by decide)
  have stateB := loop_cursor sb.loop sb.cursor tb gb 255 (by decide)
  have finalSP := stateA.stack.trans (sp.trans stateB.stack.symm)
  have finalDst := stateA.destination.trans
    (sa.output.trans (same.outputPointer.trans (stateB.destination.trans sb.output).symm))
  have returnPC := fa.pc.trans (same.returnPointer.trans fb.pc.symm)
  have tail := exit_observations fa.exitPlacement fb.exitPlacement finalSP finalDst returnPC
  have first := (entry_trace a sa).append walkedA
  have second := ((entry_observations same).symm ▸ entry_trace b sb).append walkedB
  refine ⟨_, first.append (exit_trace fa.exitPlacement fa.live),
    second.append (tail.symm ▸ exit_trace fb.exitPlacement fb.live), ?_⟩
  have startCount : powerSave.length + powerSetup.length = 18 := by decide +kernel
  have endCount : powerOutput.length + powerRestore.length = 13 := by decide +kernel
  unfold instructionBound
  simp only [List.length_append, Crypto.HMACSHA256.ARM64.decodedEvents_length]
  omega

end Crypto.Ed25519.FePow.ARM64
