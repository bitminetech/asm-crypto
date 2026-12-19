import Proofs.BlsFastVerify.ARMLinked
import Proofs.BlsFastVerify.ARMArguments
import Proofs.AES128CTR.ARM64Registers
import Proofs.BlsG2Neg.ARM64Trace

namespace Crypto.BlsFastVerify.ARM64
open Crypto.BlsFastVerify.Image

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
  fourth : t.readReg64 .x3 = site.fourth s
  fifth : t.readReg64 .x4 = site.fifth s
  temp : t.readReg64 .x24 = site.temp s
  slot : t.readReg64 .x23 = site.slot s
  point : t.readReg64 .x22 = s.readReg64 .x22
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
  refine ⟨initial.first, initial.second, initial.third, initial.fourth, initial.fifth, initial.temp,
    initial.slot, initial.point,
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

private theorem call_edge (site : CallSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.start) :
    instructionObservation site.branch (runDecoded site.arguments s) =
      ⟨base + BitVec.ofNat 64 site.offset, base + BitVec.ofInt 64 site.delta, s.sp, s.sp, []⟩ := by
  have start := prepare_effect site s
  have facts := entered_effect site base s pc
  change (⟨(runDecoded site.arguments s).pc, (entered site s).pc,
    (runDecoded site.arguments s).sp, (entered site s).sp, []⟩ : InstructionObservation) = _
  rw [call_pc site s base pc, facts.pc, start.stack, facts.stack]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem invoke_observations (site : CallSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.start) :
    invokeEvents site s = invokeEventsAt site base s.sp := by
  rw [invokeEvents, call_edge site base s pc, invokeEventsAt]
  congr 1
  rw [← pc]
  cases site <;> simp (config := {decide := true}) [CallSite.arguments,aggregateArgs,compressArgs,coreArgs,
    CallSite.start, CallSite.offset, setupEvents, decodedEvents,
    instructionObservation, dataAccesses, move, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC, BitVec.add_assoc]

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

#print axioms entered_effect
#print axioms invoke_observations
#print axioms invoke_events_length
#print axioms invoke_segment

end Crypto.BlsFastVerify.ARM64
