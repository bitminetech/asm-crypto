import Proofs.BlsEthFastAggregateVerify.ARMLinked
import Proofs.BlsEthFastAggregateVerify.ARMHeaderReplay
import Proofs.AES128CTR.ARM64Registers
import Proofs.BlsG2Neg.ARM64Trace

namespace Crypto.BlsEthFastAggregateVerify.ARM64
open Crypto.BlsEthFastAggregateVerify.Image

open Arm64 (State)
open Crypto.Baseline (Address)
open Crypto.ARM64.Imported (InstructionObservation address_delta dataAccesses instructionObservation
  loaded_fetch_of_fetch runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm call_state checkStraightLine_permitted fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG2Neg.ARM64 (replay_observes)


inductive CallSite where
  | core

def CallSite.start (_ : CallSite) : Nat := 60
def CallSite.offset (_ : CallSite) : Nat := arm64Call

def CallSite.delta (_ : CallSite) := arm64CoreDelta
def CallSite.arguments (_ : CallSite) := [addImm .x3 .x3 8]
def CallSite.branch (site : CallSite) := Arm64.Instr.bl (BitVec.ofInt 64 (site.delta - site.offset))

theorem call_sites (site : CallSite) :
    Crypto.Poly1305.ARM64.checkStraightLine program site.start site.arguments = true ∧
      Crypto.Poly1305.ARM64.decodeAt program site.offset = some site.branch := by
  cases site; decide +kernel

structure Prepared (site : CallSite) (s t : State) : Prop where
  first : t.readReg64 .x0 = s.readReg64 .x0
  second : t.readReg64 .x1 = s.readReg64 .x1
  third : t.readReg64 .x2 = s.readReg64 .x2
  fourth : t.readReg64 .x3 = s.readReg64 .x3 + 8#64
  output : t.readReg64 .x4 = s.readReg64 .x4
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 (site.offset - site.start)

theorem prepare_effect (site : CallSite) (s : State) :
    Prepared site s (runDecoded site.arguments s) := by
  cases site
  constructor <;> simp (config := {decide := true}) [CallSite.arguments,CallSite.start,
    CallSite.offset,arm64Call,runDecoded,addImm,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,Crypto.ARM64.Imported.addWithCarry64_add]

#print axioms call_sites
#print axioms prepare_effect

def entered (site : CallSite) (s : State) : State := execute site.branch (runDecoded site.arguments s)

private theorem call_pc (site : CallSite) (s : State) (base : Address)
    (here : s.pc = base + BitVec.ofNat 64 site.start) :
    (runDecoded site.arguments s).pc = base + BitVec.ofNat 64 site.offset := by
  have initial := prepare_effect site s
  have fit : site.start + (site.offset - site.start) = site.offset := by cases site; decide
  rw [initial.pc, here, BitVec.add_assoc, ← BitVec.ofNat_add, fit]

structure Entered (site : CallSite) (base : Address) (s t : State) : Prop where
  first : t.readReg64 .x0 = s.readReg64 .x0
  second : t.readReg64 .x1 = s.readReg64 .x1
  third : t.readReg64 .x2 = s.readReg64 .x2
  fourth : t.readReg64 .x3 = s.readReg64 .x3 + 8#64
  output : t.readReg64 .x4 = s.readReg64 .x4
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
  unfold entered CallSite.branch
  rw [call_state]
  refine ⟨initial.first, initial.second, initial.third, initial.fourth, initial.output,
    initial.memory, initial.stack, initial.live, ?_, ?_⟩
  · change args.pc + _ = _
    rw [callPC, BitVec.add_assoc, displacement]
  · change args.pc + 4#64 = _
    rw [callPC, BitVec.add_assoc, ← BitVec.ofNat_add]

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
  cases site; simp (config := {decide := true}) [CallSite.arguments,
    CallSite.start, CallSite.offset, arm64Call, setupEvents, decodedEvents,
    instructionObservation, dataAccesses, addImm, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC]

theorem invoke_events_length (site : CallSite) (base sp : Address) :
    (invokeEventsAt site base sp).length = (site.offset - site.start) / 4 + 1 := by
  cases site; simp [invokeEventsAt, setupEvents, CallSite.start, CallSite.offset, arm64Call]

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
  have fits : site.offset < 2^64 := by cases site; decide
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

end Crypto.BlsEthFastAggregateVerify.ARM64
