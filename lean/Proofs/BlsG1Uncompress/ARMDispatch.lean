import Proofs.BlsG1Uncompress.ARMArguments
import Proofs.AES128CTR.ARM64Registers
import Proofs.BlsG2Neg.ARM64Trace

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation address_delta dataAccesses instructionObservation
  loaded_fetch_of_fetch runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm call_state checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

def entered (site : CallSite) (s : State) : State := execute site.branch (runDecoded site.arguments s)

private theorem call_pc (site : CallSite) (s : State) (base : Address)
    (here : s.pc = base + BitVec.ofNat 64 site.start) :
    (runDecoded site.arguments s).pc = base + BitVec.ofNat 64 site.offset := by
  have initial := prepare_effect site s
  have fit : site.start + (site.offset - site.start) = site.offset := by cases site <;> decide
  rw [initial.pc, here, BitVec.add_assoc, ← BitVec.ofNat_add, fit]

structure Entered (site : CallSite) (base : Address) (s t : State) : Prop where
  first : t.readReg64 .x0 = site.first s
  second : t.readReg64 .x1 = site.second s
  third : t.readReg64 .x2 = site.third s
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  header : t.readReg64 .x21 = s.readReg64 .x21
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = base + BitVec.ofInt 64 site.delta
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 4)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1800000 in
theorem entered_effect (site : CallSite) (base : Address) (s : State)
    (here : s.pc = base + BitVec.ofNat 64 site.start) : Entered site base s (entered site s) := by
  let args := runDecoded site.arguments s
  have initial := prepare_effect site s
  have callPC : args.pc = base + BitVec.ofNat 64 site.offset := call_pc site s base here
  have displacement : BitVec.ofNat 64 site.offset + BitVec.ofInt 64 (site.delta - site.offset) =
      BitVec.ofInt 64 site.delta := by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
    congr 1
    omega
  unfold entered CallSite.branch
  rw [call_state]
  refine ⟨initial.first, initial.second, initial.third, initial.input, initial.output, initial.header,
    initial.memory, initial.stack, initial.live, ?_, ?_⟩
  · change args.pc + _ = _
    rw [callPC, BitVec.add_assoc, displacement]
  · change ((args.writeReg64 .lr (args.pc + 4#64))).readReg64 .lr = _
    simp (config := {decide := true}) [State.writeReg64, State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, callPC, BitVec.add_assoc,
      ← BitVec.ofNat_add]

def invokeEvents (site : CallSite) (s : State) : List InstructionObservation :=
  decodedEvents site.arguments s ++ [instructionObservation site.branch (runDecoded site.arguments s)]

def setupEvents (sp : Address) : Address → Nat → List InstructionObservation
  | _, 0 => []
  | pc, n + 1 => ⟨pc, pc + 4#64, sp, sp, []⟩ :: setupEvents sp (pc + 4#64) n

def invokeEventsAt (site : CallSite) (base sp : Address) : List InstructionObservation :=
  setupEvents sp (base + BitVec.ofNat 64 site.start) ((site.offset - site.start) / 4) ++
    [⟨base + BitVec.ofNat 64 site.offset, base + BitVec.ofInt 64 site.delta, sp, sp, []⟩]

private theorem parse_setup_events (s : State) :
    decodedEvents [addImm .x0 .sp 144, addImm .x1 .sp 0] s =
      setupEvents s.sp s.pc 2 := by
  simp (config := {decide := true}) [setupEvents, decodedEvents, instructionObservation, dataAccesses,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1800000 in
theorem invoke_observations (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 CallSite.parse.start) :
    invokeEvents .parse s = invokeEventsAt .parse base s.sp := by
  have aParse := argument_shapes.1
  have start := prepare_effect .parse s
  have enteredFacts := entered_effect .parse base s pc
  have edge : instructionObservation CallSite.parse.branch (runDecoded CallSite.parse.arguments s) =
      ⟨base + BitVec.ofNat 64 CallSite.parse.offset, base + BitVec.ofInt 64 CallSite.parse.delta, s.sp, s.sp, []⟩ := by
    change (⟨(runDecoded CallSite.parse.arguments s).pc, (entered .parse s).pc,
      (runDecoded CallSite.parse.arguments s).sp, (entered .parse s).sp, []⟩ : InstructionObservation) = _
    rw [call_pc .parse s base pc, enteredFacts.pc, start.stack, enteredFacts.stack]
  rw [invokeEvents, edge, invokeEventsAt]
  congr 1
  change decodedEvents [addImm .x0 .sp 144, addImm .x1 .sp 0] s = _
  rw [parse_setup_events, pc]
  rfl

private theorem square_setup_events (s : State) :
    decodedEvents [addImm .x0 .sp 0, addImm .x1 .sp 0, addImm .x2 .sp 144] s =
      setupEvents s.sp s.pc 3 := by
  simp (config := {decide := true}) [setupEvents, decodedEvents, instructionObservation, dataAccesses,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

private theorem cube_setup_events (s : State) :
    decodedEvents [addImm .x0 .sp 144, addImm .x1 .sp 0, addImm .x2 .sp 48] s =
      setupEvents s.sp s.pc 3 := by
  simp (config := {decide := true}) [setupEvents, decodedEvents, instructionObservation, dataAccesses,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

private theorem multiply_edge (site : CallSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.start) :
    instructionObservation site.branch (runDecoded site.arguments s) =
      ⟨base + BitVec.ofNat 64 site.offset, base + BitVec.ofInt 64 site.delta, s.sp, s.sp, []⟩ := by
  have start := prepare_effect site s
  have facts := entered_effect site base s pc
  change (⟨(runDecoded site.arguments s).pc, (entered site s).pc,
    (runDecoded site.arguments s).sp, (entered site s).sp, []⟩ : InstructionObservation) = _
  rw [call_pc site s base pc, facts.pc, start.stack, facts.stack]

theorem square_observations (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 CallSite.square.start) :
    invokeEvents .square s = invokeEventsAt .square base s.sp := by
  rw [invokeEvents, multiply_edge .square base s pc, invokeEventsAt]
  congr 1
  change decodedEvents [addImm .x0 .sp 0, addImm .x1 .sp 0, addImm .x2 .sp 144] s = _
  rw [square_setup_events, pc]
  rfl

theorem cube_observations (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 CallSite.cube.start) :
    invokeEvents .cube s = invokeEventsAt .cube base s.sp := by
  rw [invokeEvents, multiply_edge .cube base s pc, invokeEventsAt]
  congr 1
  change decodedEvents [addImm .x0 .sp 144, addImm .x1 .sp 0, addImm .x2 .sp 48] s = _
  rw [cube_setup_events, pc]
  rfl

private theorem addition_setup_events (s : State) :
    decodedEvents [.adr false .x9 (BitVec.ofNat 64 (arm64FourDelta - 0x130)),
      addImm .x0 .sp 48, move .x1 .x9, addImm .x2 .sp 144] s = setupEvents s.sp s.pc 4 := by
  simp (config := {decide := true}) [setupEvents, decodedEvents, instructionObservation, dataAccesses,
    addImm, move, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.execLogicalShift, Arm64.evalLogical, State.readReg, State.writeReg, State.writeReg64,
    State.advancePC, BitVec.add_assoc]

theorem addition_observations (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 CallSite.add.start) :
    invokeEvents .add s = invokeEventsAt .add base s.sp := by
  rw [invokeEvents, multiply_edge .add base s pc, invokeEventsAt]
  congr 1
  change decodedEvents [.adr false .x9 (BitVec.ofNat 64 (arm64FourDelta - 0x130)),
      addImm .x0 .sp 48, move .x1 .x9, addImm .x2 .sp 144] s = _
  rw [addition_setup_events, pc]
  rfl

private theorem sqrt_setup_events (s : State) :
    decodedEvents [addImm .x0 .sp 144, addImm .x1 .sp 48] s = setupEvents s.sp s.pc 2 := by
  simp (config := {decide := true}) [setupEvents, decodedEvents, instructionObservation, dataAccesses,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem sqrt_observations (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 CallSite.sqrt.start) :
    invokeEvents .sqrt s = invokeEventsAt .sqrt base s.sp := by
  rw [invokeEvents, multiply_edge .sqrt base s pc, invokeEventsAt]
  congr 1
  change decodedEvents [addImm .x0 .sp 144, addImm .x1 .sp 48] s = _
  rw [sqrt_setup_events, pc]
  rfl

private theorem sign_setup_events (s : State) :
    decodedEvents [addImm .x0 .sp 48, addImm .x1 .sp 192] s = setupEvents s.sp s.pc 2 := by
  simp (config := {decide := true}) [setupEvents, decodedEvents, instructionObservation, dataAccesses,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem sign_observations (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 CallSite.sign.start) :
    invokeEvents .sign s = invokeEventsAt .sign base s.sp := by
  rw [invokeEvents, multiply_edge .sign base s pc, invokeEventsAt]
  congr 1
  change decodedEvents [addImm .x0 .sp 48, addImm .x1 .sp 192] s = _
  rw [sign_setup_events, pc]
  rfl

private theorem negate_setup_events (s : State) :
    decodedEvents [addImm .x0 .sp 144, addImm .x1 .sp 48] s = setupEvents s.sp s.pc 2 := by
  simp (config := {decide := true}) [setupEvents, decodedEvents, instructionObservation, dataAccesses,
    addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem negate_observations (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 CallSite.negate.start) :
    invokeEvents .negate s = invokeEventsAt .negate base s.sp := by
  rw [invokeEvents, multiply_edge .negate base s pc, invokeEventsAt]
  congr 1
  change decodedEvents [addImm .x0 .sp 144, addImm .x1 .sp 48] s = _
  rw [negate_setup_events, pc]
  rfl

theorem invoke_events_length (site : CallSite) (base sp : Address) :
    (invokeEventsAt site base sp).length = (site.offset - site.start) / 4 + 1 := by
  cases site <;> simp [invokeEventsAt, setupEvents, CallSite.start, CallSite.offset]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1800000 in
theorem invoke_segment {base : Address} (site : CallSite) {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 site.start)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (invokeEvents site s) (entered site s) := by
  let args := runDecoded site.arguments s
  have facts := prepare_effect site s
  have decoded := (call_sites site).1
  obtain ⟨events, schedule⟩ := fragment_replay decoded pc loaded (facts.live.trans live)
  have permitted := checkStraightLine_permitted decoded
  have preserved := schedule.keeps_code permitted loaded
  have atCall : args.pc = base + BitVec.ofNat 64 site.offset := call_pc site s base pc
  have fits : site.offset < 2^64 := by cases site <;> decide
  have offset : (args.pc - base).toNat = site.offset := by
    rw [atCall, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (imageAt base .wrapper).fetch args.pc = some site.branch := by
    change (((imageAt base .wrapper).readWordOff (args.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact (call_sites site).2
  have running : (entered site s).status = .Running := (entered_effect site base s pc).live.trans live
  have edge : LinkedExecution (imageAt base) args [instructionObservation site.branch args] (entered site s) :=
    .step (routine := Image.wrapper) (.call _) (facts.live.trans live) declared
      (loaded_fetch_of_fetch preserved declared) (.nil _ running)
  unfold invokeEvents
  rw [← replay_observes schedule]
  exact (replay_linked (imageAt := imageAt base) (routine := Image.wrapper) schedule permitted).append edge

end Crypto.BlsG1Uncompress.ARM64
