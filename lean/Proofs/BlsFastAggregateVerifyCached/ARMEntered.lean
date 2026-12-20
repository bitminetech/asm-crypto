import Proofs.BlsFastAggregateVerifyCached.ARMArguments

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm)


open Crypto.Baseline (Address)

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay)
open Crypto.BlsG2Neg.ARM64 (replay_observes)

def entered (site : CallSite) (s : State) := called site (runDecoded site.arguments s)

theorem Prepared.at_call {site : CallSite} {base : Address} {s t : State} (h : Prepared site s t)
    (pc : s.pc = base + BitVec.ofNat 64 site.start) :
    t.pc = base + BitVec.ofNat 64 site.offset := by
  have fit : site.start + (site.offset - site.start) = site.offset := by cases site <;> decide
  rw [h.pc,pc,BitVec.add_assoc,← BitVec.ofNat_add,fit]

structure Entered (site : CallSite) (base : Address) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofInt 64 site.delta
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (site.offset + 4)
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tp : t.tpidrEl0 = s.tpidrEl0
  first : t.readReg64 .x0 = site.first s
  second : t.readReg64 .x1 = site.second s
  third : t.readReg64 .x2 = site.third s
  fourth : t.readReg64 .x3 = site.fourth s
  fifth : t.readReg64 .x4 = site.fifth s
  r18 : t.readReg64 .x18 = s.readReg64 .x18
  r19 : t.readReg64 .x19 = s.readReg64 .x19
  r20 : t.readReg64 .x20 = s.readReg64 .x20
  r21 : t.readReg64 .x21 = s.readReg64 .x21
  r22 : t.readReg64 .x22 = s.readReg64 .x22
  r23 : t.readReg64 .x23 = s.readReg64 .x23
  r24 : t.readReg64 .x24 = s.readReg64 .x24
  r25 : t.readReg64 .x25 = s.readReg64 .x25
  r26 : t.readReg64 .x26 = s.readReg64 .x26
  r27 : t.readReg64 .x27 = s.readReg64 .x27
  r28 : t.readReg64 .x28 = s.readReg64 .x28
  r29 : t.readReg64 .x29 = s.readReg64 .x29

theorem entered_effect (site : CallSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.start) :
    Entered site base s (entered site s) := by
  have h := arguments_effect site s
  rw [entered,call_effect site _ base (h.at_call pc)]
  refine ⟨rfl,
    rfl,
    h.stack,
    h.memory,
    h.live,
    h.vectors,
    h.fpsr,
    h.tp,
    h.first,
    h.second,
    h.third,
    h.fourth,
    h.fifth,
    h.r18,
    h.r19,
    h.r20,
    h.r21,
    h.r22,
    h.r23,
    h.r24,
    h.r25,
    h.r26,
    h.r27,
    h.r28,
    h.r29⟩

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
  have start := arguments_effect site s
  have facts := entered_effect site base s pc
  change (⟨(runDecoded site.arguments s).pc, (entered site s).pc,
    (runDecoded site.arguments s).sp, (entered site s).sp, []⟩ : InstructionObservation) = _
  rw [start.at_call pc, facts.pc, start.stack, facts.stack]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem invoke_observations (site : CallSite) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 site.start) :
    invokeEvents site s = invokeEventsAt site base s.sp := by
  rw [invokeEvents, call_edge site base s pc, invokeEventsAt]
  congr 1
  rw [← pc]
  cases site <;> simp (config := {decide := true}) [CallSite.arguments,
    CallSite.start, CallSite.offset, setupEvents, decodedEvents,
    instructionObservation, dataAccesses, addImm,move,Arm64.execLogicalShift,Arm64.evalLogical,
    Arm64.shiftVal,Arm64.shift64, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64, State.advancePC]

theorem invoke_events_length (site : CallSite) (base sp : Address) :
    (invokeEventsAt site base sp).length = (site.offset - site.start) / 4 + 1 := by
  cases site <;> simp [invokeEventsAt, setupEvents, CallSite.start, CallSite.offset]


theorem invoke_segment {base : Address} (site : CallSite) {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 site.start)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (imageAt base) s (invokeEventsAt site base s.sp) (entered site s) := by
  have facts := arguments_effect site s
  have decoded := (call_sites site).1
  obtain ⟨events, schedule⟩ := fragment_replay decoded pc loaded (facts.live.trans live)
  have permitted := checkStraightLine_permitted decoded
  have preserved := schedule.keeps_code permitted loaded
  have edge := call_replay site _ base (facts.at_call pc) (facts.live.trans live) preserved
  rw [← invoke_observations site base s pc,invokeEvents,← replay_observes schedule]
  exact (replay_linked (imageAt := imageAt base) (routine := Image.wrapper) schedule permitted).append edge

#print axioms Prepared.at_call
#print axioms entered_effect
#print axioms invoke_observations
#print axioms invoke_events_length
#print axioms invoke_segment

end Crypto.BlsFastAggregateVerifyCached.ARM64
