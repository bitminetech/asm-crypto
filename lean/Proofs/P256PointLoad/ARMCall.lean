import Proofs.P256PointLoad.ARMField

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay call_state)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

inductive Routine where
  | parent
  | arithmetic (operation : FieldOp)

def imageAt (base : BitVec 64) : Routine → Arm64.Program
  | .parent => codeImage base
  | .arithmetic operation => fieldImage base operation

def fieldEntered (call : FieldCall) (s : State) : State :=
  runDecoded [fieldJump call] (runDecoded (fieldArgs call) s)

structure EnteredCall (base : BitVec 64) (call : FieldCall) (s t : State) : Prop where
  entry : t.pc = base + childOffset call.operation
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (call.first + 20)
  output : t.readReg64 .x0 = argumentAt s call.output
  lhs : t.readReg64 .x1 = argumentAt s call.lhs
  rhs : t.readReg64 .x2 = argumentAt s call.rhs
  pool : t.readReg64 .x3 = s.readReg64 .x28
  parentOutput : t.readReg64 .x19 = s.readReg64 .x19
  parentInput : t.readReg64 .x20 = s.readReg64 .x20
  parentPool : t.readReg64 .x28 = s.readReg64 .x28
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status

private theorem call_site_fits : ∀ call ∈ fieldCalls, call.first + 16 < 2 ^ 64 := by decide +kernel

private theorem branch_fields (s : State) (delta : BitVec 64) (register : BitVec 5) (other : register ≠ 30#5) :
    (runDecoded [.bl delta] s).readReg64 (.gpr register) = s.readReg64 (.gpr register) := by
  change (Crypto.ChaCha20.ARM64.execute (.bl delta) s).readReg64 (.gpr register) = _
  rw [call_state]
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.Reg.lr,
    Arm64.RegFile.read, Arm64.RegFile.write, other]

theorem field_entered_effect {base : BitVec 64} (call : FieldCall) (s : State)
    (selected : call ∈ fieldCalls) (start : s.pc = base + BitVec.ofNat 64 call.first) :
    EnteredCall base call s (fieldEntered call s) := by
  let args := runDecoded (fieldArgs call) s
  let entered := runDecoded [fieldJump call] args
  have effect := field_args_effect call s selected
  have argsPC : args.pc = base + BitVec.ofNat 64 (call.first + 16) := by
    rw [effect.pc, start, BitVec.add_assoc, BitVec.ofNat_add]
  have same (r : BitVec 5) (other : r ≠ 30#5) := branch_fields args call.delta r other
  refine ⟨?_, ?_, (same 0 (by decide)).trans effect.output, (same 1 (by decide)).trans effect.lhs,
    (same 2 (by decide)).trans effect.rhs, (same 3 (by decide)).trans effect.pool,
    (same 19 (by decide)).trans effect.parentOutput, (same 20 (by decide)).trans effect.parentInput,
    (same 28 (by decide)).trans effect.parentPool, effect.stack, effect.memory, effect.status⟩
  · change args.pc + call.delta = _
    rw [argsPC, BitVec.add_assoc, (field_call_images call selected).2.2]
  · have lr : entered.readReg64 .lr = args.pc + 4#64 := by
      change (Crypto.ChaCha20.ARM64.execute (.bl call.delta) args).readReg64 .lr = _
      simp [call_state, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
        Arm64.Reg.lr, Arm64.RegFile.read, Arm64.RegFile.write]
    change entered.readReg64 .lr = _
    rw [lr, argsPC, BitVec.add_assoc, BitVec.ofNat_add, BitVec.ofNat_add]
    simp only [BitVec.add_assoc]
    rfl

def enteredEvents (call : FieldCall) (s : State) : List InstructionObservation :=
  decodedEvents (fieldArgs call) s ++ [instructionObservation (fieldJump call) (runDecoded (fieldArgs call) s)]

def fieldEvents (call : FieldCall) (s : State) : List InstructionObservation :=
  enteredEvents call s ++ decodedEvents (fieldCode call.operation) (fieldEntered call s)

theorem field_events_length (call : FieldCall) (s : State) : (fieldEvents call s).length ≤ 223 := by
  have args : (fieldArgs call).length = 4 := rfl
  have body : (fieldCode call.operation).length ≤ 218 := by cases call.operation <;> decide +kernel
  simp only [fieldEvents, enteredEvents, List.length_append, List.length_singleton,
    Crypto.HMACSHA256.ARM64.decodedEvents_length, args]
  omega

theorem field_entered_path {base : BitVec 64} (call : FieldCall) (s : State)
    (selected : call ∈ fieldCalls) (start : s.pc = base + BitVec.ofNat 64 call.first)
    (active : s.status = .Running) (image : (codeImage base).CodeLoaded s.mem) :
    LinkedExecution (imageAt base) s (enteredEvents call s) (fieldEntered call s) := by
  let args := runDecoded (fieldArgs call) s
  have effect := field_args_effect call s selected
  have argsLive : args.status = .Running := effect.status.trans active
  have argsImage : (codeImage base).CodeLoaded args.mem := by rw [effect.memory]; exact image
  have argsPC : args.pc = base + BitVec.ofNat 64 (call.first + 16) := by
    rw [effect.pc, start, BitVec.add_assoc, BitVec.ofNat_add]
  obtain ⟨events, setupReplay⟩ := fragment_replay (field_call_images call selected).1 start image argsLive
  have relative : (args.pc - base).toNat = call.first + 16 := by
    rw [argsPC, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (call_site_fits call selected)]
  have decoded : (codeImage base).fetch args.pc = some (fieldJump call) := by
    change (((codeImage base).readWordOff (args.pc - base).toNat).bind Arm64.decode) = _
    rw [relative]
    exact (field_call_images call selected).2.1
  have middle : LinkedExecution (imageAt base) args [instructionObservation (fieldJump call) args] (fieldEntered call s) :=
    LinkedExecution.step (routine := Routine.parent) (.call call.delta) argsLive decoded
      (loaded_fetch_of_fetch argsImage decoded) (.nil _ argsLive)
  have afterArgs := replay_linked (imageAt := imageAt base) (routine := Routine.parent) setupReplay
    (checkStraightLine_permitted (field_call_images call selected).1)
  rw [setupReplay.decoded_events] at afterArgs
  exact afterArgs.append middle

structure CompletedFieldCall (base : BitVec 64) (call : FieldCall) (s t : State) (value : Words) : Prop where
  returnPC : t.pc = base + BitVec.ofNat 64 (call.first + 20)
  memory : t.mem = writeLimbs s.mem (argumentAt s call.output) value
  value : value.value = fieldValue call.operation (readLimbs s.mem (s.readReg64 .x28)).value
    (readLimbs s.mem (argumentAt s call.lhs)).value (readLimbs s.mem (argumentAt s call.rhs)).value
  stack : t.sp = s.sp
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  running : t.status = .Running

theorem field_call_replay {base : BitVec 64} (call : FieldCall) (s : State)
    (selected : call ∈ fieldCalls) (start : s.pc = base + BitVec.ofNat 64 call.first)
    (active : s.status = .Running) (caller : (codeImage base).CodeLoaded s.mem)
    (callee : (fieldImage base call.operation).CodeLoaded s.mem)
    (resources : fieldAccess call.operation (fieldEntered call s))
    (left : (readLimbs s.mem (argumentAt s call.lhs)).value < (readLimbs s.mem (s.readReg64 .x28)).value)
    (right : (readLimbs s.mem (argumentAt s call.rhs)).value < (readLimbs s.mem (s.readReg64 .x28)).value) :
    ∃ value, LinkedExecution (imageAt base) s (fieldEvents call s) (fieldRun call.operation (fieldEntered call s)) ∧
      CompletedFieldCall base call s (fieldRun call.operation (fieldEntered call s)) value := by
  let entered := fieldEntered call s
  have view := field_entered_effect call s selected start
  have grantLeft : (fieldRead entered .x1).value < (fieldRead entered .x3).value := by
    unfold fieldRead
    rw [view.memory, view.lhs, view.pool]
    exact left
  have grantRight : (fieldRead entered .x2).value < (fieldRead entered .x3).value := by
    unfold fieldRead
    rw [view.memory, view.rhs, view.pool]
    exact right
  obtain ⟨value, effect⟩ := field_effect call.operation entered resources grantLeft grantRight
  have head := field_entered_path call s selected start active caller
  have calleeLoaded : (fieldImage base call.operation).CodeLoaded entered.mem := by rw [view.memory]; exact callee
  have running := effect.live.trans (view.status.trans active)
  obtain ⟨body, replay⟩ := field_replay view.entry calleeLoaded running
  have instructions : (fieldCode call.operation).all Crypto.Poly1305.ARM64.localInstruction = true := by
    cases call.operation <;> decide +kernel
  have tail := replay_linked (imageAt := imageAt base) (routine := Routine.arithmetic call.operation) replay instructions
  rw [replay.decoded_events] at tail
  refine ⟨value, head.append tail, ⟨effect.pc.trans view.link, ?_, ?_, effect.stack.trans view.stack,
    (effect.nonvolatile.regs 20 (by decide)).trans view.parentInput,
    (effect.nonvolatile.regs 19 (by decide)).trans view.parentOutput,
    (effect.nonvolatile.regs 28 (by decide)).trans view.parentPool, running⟩⟩
  · rw [effect.memory, view.memory, view.output]
  · rw [effect.value]
    unfold fieldRead
    rw [view.memory, view.pool, view.lhs, view.rhs]

end Crypto.P256.PointLoad.ARM64
