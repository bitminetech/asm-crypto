import Proofs.KzgBlobToPoly.ARMResources
import Proofs.KzgBlobToPoly.ARMControl
import Proofs.KzgBlobToPoly.ARMEnter

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure Cursor {base : Word} (c : Invocation base) (s : State) (i : Nat) : Prop where
  pc : s.pc = base + 44#64
  live : s.status = .Running
  stack : s.sp = c.cpu.sp - 96#64
  output : s.readReg64 .x19 = c.cpu.readReg64 .x2
  input : s.readReg64 .x20 = c.cpu.readReg64 .x0
  count : s.readReg64 .x21 = BitVec.ofNat 64 c.n
  index : s.readReg64 .x22 = BitVec.ofNat 64 i

theorem initialized {base : Word} (c : Invocation base) :
    Cursor c (entered c.cpu) 0 := by
  have fields := enter_fields c
  exact ⟨fields.pc.trans (congrArg (· + 44#64) c.pc), fields.live.trans c.live, fields.stack,
    fields.output, fields.input, fields.count.trans c.count, fields.index⟩

theorem enter_path {base : Word} (c : Invocation base) :
    ∃ events, events.length = 11 ∧ LinkedExecution (imageAt base) c.cpu events (entered c.cpu) := by
  have loc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, replay, ran⟩ := wrapper_fragment fragments_checked.1 loc (c.loaded .wrapper) ((enter_effect c).symm ▸ (initialized c).live)
  exact ⟨events, replay.event_count.trans (by decide +kernel), (enter_effect c) ▸ ran⟩

theorem test_address {base : Word} {c : Invocation base} {s : State} {i : Nat}
    (point : Cursor c s i) (bound : i ≤ c.n) :
    (tested s).pc = base + (if c.n ≤ i then 76#64 else 52#64) := by
  have iFits : i < 2^64 := Nat.lt_of_le_of_lt bound c.count_fits
  rw [test_effect]
  change s.pc + (if (s.readReg64 .x21).toNat ≤ (s.readReg64 .x22).toNat then 32#64 else 8#64) = _
  rw [point.pc, point.count, point.index, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt c.count_fits, Nat.mod_eq_of_lt iFits]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem test_path {base : Word} {c : Invocation base} {s : State} {i : Nat}
    (point : Cursor c s i) (resources : ParserResources c s) :
    ∃ events, events.length = 2 ∧ LinkedExecution (imageAt base) s events (tested s) ∧
      events = decodedEvents testIndex s := by
  have live : (tested s).status = .Running := by rw [test_effect]; exact point.live
  obtain ⟨events, replay, ran⟩ := wrapper_fragment fragments_checked.2.1 point.pc
    (resources.loaded .wrapper) live
  exact ⟨events, replay.event_count.trans (by decide +kernel), ran, replay.decoded_events⟩

def callState (s : State) : State := execute call (arguments (tested s))

def preparationTrace (s : State) : List InstructionObservation :=
  decodedEvents testIndex s ++ decodedEvents operands (tested s) ++
    [instructionObservation call (arguments (tested s))]

structure Prepared {base : Word} (c : Invocation base) (s target : State) (i : Nat) : Prop where
  atParser : AtParser c target i
  memory : target.mem = s.mem
  outReg : target.readReg64 .x19 = s.readReg64 .x19
  inReg : target.readReg64 .x20 = s.readReg64 .x20
  countReg : target.readReg64 .x21 = s.readReg64 .x21
  indexReg : target.readReg64 .x22 = s.readReg64 .x22
  path : ∃ events, events.length = 5 ∧ LinkedExecution (imageAt base) s events target ∧
    events = preparationTrace s

set_option maxHeartbeats 3000000 in
theorem prepare {base : Word} {c : Invocation base} {s : State} {i : Nat}
    (point : Cursor c s i) (index : i < c.n) (resources : ParserResources c s) :
    Prepared c s (callState s) i := by
  have loc : (tested s).pc = base + 52#64 := by
    rw [test_address point (Nat.le_of_lt index), if_neg (Nat.not_le.mpr index)]
  have callPC : (arguments (tested s)).pc = base + BitVec.ofNat 64 arm64ParserCall := by
    rw [arguments_effect]
    change (tested s).pc + 8#64 = _
    rw [loc, BitVec.add_assoc]
    rfl
  have targetPC : (callState s).pc = parserBase base := by
    unfold callState call
    rw [call_state]
    change (arguments (tested s)).pc + BitVec.ofInt 64 (arm64ParserDelta - arm64ParserCall) = _
    rw [callPC, BitVec.add_assoc]
    rfl
  have link : (callState s).readReg64 .lr = base + 64#64 := by
    unfold callState call
    rw [call_state]
    change (arguments (tested s)).pc + 4#64 = _
    rw [callPC, BitVec.add_assoc]
    rfl
  have liveArgs : (arguments (tested s)).status = .Running := by
    rw [arguments_effect, test_effect]
    exact point.live
  have liveCall : (callState s).status = .Running := by
    unfold callState call
    rw [call_state]
    exact liveArgs
  have regs : ∀ r : Reg, (tested s).readReg64 r = s.readReg64 r := by intro r; rw [test_effect]; rfl
  have addrOut : (callState s).readReg64 .x1 = (valueArea (c.cpu.readReg64 .x2) c.n i).base := by
    unfold callState call
    rw [call_state, arguments_effect]
    change (tested s).readReg64 .x19 + ((tested s).readReg64 .x22 <<< 5) = _
    rw [regs, regs, point.output, point.index, index_shift]
    rfl
  have addrIn : (callState s).readReg64 .x0 = (valueArea (c.cpu.readReg64 .x0) c.n i).base := by
    unfold callState call
    rw [call_state, arguments_effect]
    change (tested s).readReg64 .x20 + ((tested s).readReg64 .x22 <<< 5) = _
    rw [regs, regs, point.input, point.index, index_shift]
    rfl
  have mem : (callState s).mem = s.mem := by
    unfold callState call
    rw [call_state, arguments_effect, test_effect]
    rfl
  have sp : (callState s).sp = c.cpu.sp - 96#64 := by
    unfold callState call
    rw [call_state, arguments_effect, test_effect]
    exact point.stack
  obtain ⟨first, nFirst, left, firstEq⟩ := test_path point resources
  obtain ⟨args, replay, middle⟩ := wrapper_fragment fragments_checked.2.2.1 loc
    (left.keeps_code (resources.loaded .wrapper)) liveArgs
  have right : LinkedExecution (imageAt base) (arguments (tested s))
      [instructionObservation call (arguments (tested s))] (callState s) :=
    wrapper_step callPC (by decide) fragments_checked.2.2.2.1
      (middle.keeps_code (left.keeps_code (resources.loaded .wrapper))) liveArgs (.call _) liveCall
  refine ⟨⟨targetPC, liveCall, sp, addrOut, addrIn, link⟩, mem, ?_, ?_, ?_, ?_,
    ⟨first ++ args ++ _, ?_, (left.append middle).append right, ?_⟩⟩
  · unfold callState call; rw [call_state, arguments_effect]; exact regs .x19
  · unfold callState call; rw [call_state, arguments_effect]; exact regs .x20
  · unfold callState call; rw [call_state, arguments_effect]; exact regs .x21
  · unfold callState call; rw [call_state, arguments_effect]; exact regs .x22
  · simp only [List.length_append, List.length_cons, List.length_nil, nFirst, replay.event_count]
    decide
  · rw [preparationTrace, firstEq, replay.decoded_events]

end Crypto.Kzg.BlobToPoly.ARM64
