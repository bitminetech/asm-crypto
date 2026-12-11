import Proofs.Ed25519PointMul.ARM64Output

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine callerLeave addImm leave_caller releaseLocals release_locals)
open Crypto.HMACSHA256.ARM64
  (restoreState restoreRegs savedRegister frameMem read64_eq_of_cells writeWords_word
    decodedEvents frameReturnEvents restore_code_events)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)

def okCode : List Instr := [.moveWide .W64 .MOVZ .x0 0#16 0]
def okState (s : State) := runDecoded okCode s
def returned (s : State) := runDecoded mulRestore s

theorem restore_decodes : checkStraightLine pointMulProgram 412 mulRestore = true := by decide +kernel

theorem ok_decodes : checkStraightLine pointMulProgram 408 okCode = true := by decide +kernel

theorem pointerRestoreAddress {s t : State} (stack : t.sp = s.sp - 480#64) :
    t.sp + 384#64 = s.sp - 96#64 := by rw [stack]; bv_omega

structure ReturnResult (s out : State) : Prop where
  pc : out.pc = s.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = s.sp
  status : out.readReg64 .x0 = 0#64
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)

def returnTrace (pc sp lr : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp + 384#64, []⟩] ++
    frameReturnEvents (pc + 8#64) (sp + 384#64) 96#64 lr

set_option maxHeartbeats 1700000 in
theorem restoreReplay {base : Word} {t : State} {events}
    (c : Invocation base) (prior : LinkedExecution (image base) c.cpu events t)
    (pc : t.pc = base + 408#64) (status : t.status = .Running) (stack : t.sp = c.cpu.sp - 480#64)
    (saved : ∀ j : Fin 96, let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 j.val
      t.mem.cells p = (frameMem c.cpu 96#64).cells p) :
    ∃ out e, LinkedExecution (image base) t e out ∧ e.length = 9 ∧
      ReturnResult c.cpu out ∧ out.mem = t.mem ∧ e = returnTrace t.pc t.sp (c.cpu.readReg64 .lr) := by
  let ready := okState t
  have ok : ready.readReg64 .x0 = 0#64 := by
    simp (config := {decide := true}) [ready, okState, okCode, runDecoded, execInstWithSvc, execMoveWide,
      State.readReg64, State.writeReg64, State.writeReg, State.advancePC, RegFile.read, RegFile.write]
  obtain ⟨head, headRun, headCount, headTrace⟩ := localFragment_exact ok_decodes pc (prior.keeps_code c.wrapper)
    (show ready.status = .Running from status)
  have readyPC : ready.pc = base + 412#64 := by
    change t.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have entrySP : ready.sp + 384#64 = c.cpu.sp - 96#64 := pointerRestoreAddress stack
  have aligned : (ready.sp + 384#64 &&& 15#64 == 0#64) = true := by
    rw [entrySP, BitVec.sub_eq_add_neg]
    exact beq_iff_eq.mpr (PointAdd.ARM64.addAligned16 _ _ (beq_iff_eq.mp c.stackAligned) (by decide))
  have read (i : Fin 12) : ready.mem.canRead (ready.sp + 384#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [entrySP]
    have location : c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (1120 + 8 * i.val) := by
      unfold stackRegion
      simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
      bv_omega
    rw [location]
    exact keepsReadable (prior.append headRun) _ 8
      (caller_region_read _ _ (stackFits c) c.stackRead _ 8
        (by change 1120 + 8 * i.val + 8 ≤ 1216; have := i.isLt; omega))
  have exactRestore : returned ready = restoreState (releaseLocals ready 384#12) 96#64 :=
    leave_caller ready 384#12 aligned read
  have awake : (returned ready).status = .Running := by rw [exactRestore]; exact status
  obtain ⟨tail, tailRun, tailCount, tailTrace⟩ := localFragment_exact restore_decodes readyPC
    (headRun.keeps_code (prior.keeps_code c.wrapper)) awake
  let release := releaseLocals ready 384#12
  have restoredSlot (i : Fin 12) : release.mem.read64 (release.sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    change t.mem.read64 (ready.sp + 384#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [entrySP]
    have same : t.mem.read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        (frameMem c.cpu 96#64).read64 (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact saved ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    rw [same, frameMem]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  refine ⟨returned ready, head ++ tail, headRun.append tailRun, ?_, ⟨?_, awake, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.length_append, headCount, tailCount]
    rfl
  · rw [exactRestore]
    exact restoredSlot ⟨1, by decide⟩
  · rw [exactRestore]
    change ready.sp + 384#64 + 96#64 = _
    rw [entrySP]
    bv_omega
  · rw [exactRestore]
    have keeps : (restoreState release 96#64).readReg64 .x0 = ready.readReg64 .x0 := by
      simp (config := {decide := true}) [restoreState, restoreRegs, release, releaseLocals, Reg.lr,
        State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.setPC, State.advancePC,
        RegFile.read, RegFile.write]
    exact keeps.trans ok
  · rw [exactRestore]
    intro i
    have computed : (restoreState release 96#64).readReg64 (savedRegister i.val) =
        release.mem.read64 (release.sp + BitVec.ofNat 64 (8 * i.val)) := by fin_cases i <;> rfl
    exact computed.trans (restoredSlot i)
  · rw [exactRestore]
    rfl

  · rw [headTrace, tailTrace, observe_eq_decoded, mulRestore, callerLeave, observe_eq_decoded]
    change [_] ++ instructionObservation (addImm .sp .sp 384#12) ready ::
      decodedEvents _ (execute (addImm .sp .sp 384#12) ready) = _
    rw [release_locals, restore_code_events release 96#64 (show release.spAligned = true from aligned) read]
    have lr : release.mem.read64 (release.sp + 8#64) = c.cpu.readReg64 .lr := restoredSlot ⟨1, by decide⟩
    rw [lr]
    have localEvent : instructionObservation (addImm .sp .sp 384#12) ready =
        ⟨ready.pc, release.pc, ready.sp, release.sp, []⟩ := by
      change InstructionObservation.mk _ (execute (addImm .sp .sp 384#12) ready).pc _
        (execute (addImm .sp .sp 384#12) ready).sp [] = _
      rw [release_locals]
    rw [localEvent]
    have pcEq : release.pc = t.pc + 8#64 := by
      change t.pc + 4#64 + 4#64 = _
      rw [BitVec.add_assoc]
      rfl
    change [_] ++ _ :: frameReturnEvents release.pc release.sp 96#64 _ = _
    rw [pcEq]
    rfl

structure SerialResult (base : Word) (c : Invocation base) (out : State) : Prop where
  result : Result (scalarAt c.cpu (inputScalar c.cpu).base) (pointAt c.cpu (inputPoint c.cpu).base)
    (pointAt out (outputPoint c.cpu).base) c.inputValid
  returns : ReturnResult c.cpu out
  frame : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(outputPoint c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

set_option maxHeartbeats 1700000 in
theorem serialResult {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution (image base) c.cpu events out ∧ events.length ≤ 847701 ∧ SerialResult base c out ∧
      ∃ start finish rounds, LoopStart base c.cpu start ∧ LoopTrace base 256 start finish rounds ∧
        events = startTrace c.cpu.pc c.cpu.sp (inputPoint c.cpu).base ++ rounds ++
          (outputTrace (base + 312#64) (c.cpu.sp - 480#64) (c.cpu.readReg64 .x2) 4 ++
            returnTrace (base + 408#64) (c.cpu.sp - 480#64) (c.cpu.readReg64 .lr)) := by
  obtain ⟨s, entry, entryRun, entryCount, phase, value, start, rounds, started, loopTrace, entryTrace⟩ := accumulate c
  obtain ⟨t, copy, copyRun, copyCount, copied, copyTraceEq⟩ := outputReplay c phase entryRun 4 (by decide)
  have pc : t.pc = base + 408#64 := by rw [copied.pc, phase.pc, BitVec.add_assoc]; rfl
  have saves (i : Fin 96) : let p := c.cpu.sp - 96#64 + BitVec.ofNat 64 i.val
      t.mem.cells p = (frameMem c.cpu 96#64).cells p := by
    dsimp
    rw [copied.memory, outputFrame c phase 4 (by decide) _ (fun h => c.outputSeparate _ ⟨physicalSlot c i, h⟩)]
    exact phase.saved i
  obtain ⟨out, ret, retRun, retCount, retABI, retMem, retTrace⟩ := restoreReplay c (entryRun.append copyRun) pc
    (copied.live.trans phase.live) (copied.stack.trans phase.stack) saves
  refine ⟨out, _, entryRun.append (copyRun.append retRun), ?_, ⟨?_, retABI, ?_⟩, ⟨start, s, rounds, started, loopTrace, ?_⟩⟩
  · rw [List.length_append, List.length_append, copyCount, retCount]
    omega
  · have destination := outputBinding copied
    rw [phase.pointer] at destination
    change Result _ _ (pointAt out (c.cpu.readReg64 .x2)) _
    have same : pointAt out (c.cpu.readReg64 .x2) = pointAt t (c.cpu.readReg64 .x2) := by
      unfold pointAt
      rw [retMem]
    rw [same, destination]
    exact value
  · intro p stk dst
    rw [retMem, copied.memory, outputFrame c phase 4 (by decide) _ dst]
    exact phase.outside p stk

  · rw [entryTrace, copyTraceEq, retTrace, phase.pc, phase.stack, phase.pointer, pc, copied.stack, phase.stack]

#print axioms serialResult

end Crypto.Ed25519.PointMul.ARM64
