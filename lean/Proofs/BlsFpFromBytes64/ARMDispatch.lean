import Proofs.BlsFpFromBytes64.ARMArguments

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (Replay call_state checkStraightLine checkStraightLine_permitted
  decodeAt fragment_replay)

def Stage.setupOffset : Stage → Nat
  | .low => 116
  | .high => 136
  | .sum => 152

def Stage.callOffset : Stage → Nat
  | .low => 132
  | .high => 148
  | .sum => 164

def Stage.delta : Stage → Int
  | .low | .high => arm64MulDelta
  | .sum => arm64AddDelta

def Stage.callee : Stage → Image
  | .low | .high => .mul
  | .sum => .add

def Stage.branch (i : Stage) : Instr :=
  .bl (BitVec.ofInt 64 (i.delta - i.callOffset))

def stateArgs (i : Stage) (s : State) : State := runDecoded i.arguments s

def entered (i : Stage) (s : State) : State := execute i.branch (stateArgs i s)

theorem stage_setup (i : Stage) :
    checkStraightLine wrapperImage i.setupOffset i.arguments = true := by cases i <;> decide +kernel

theorem stage_call (i : Stage) :
    decodeAt wrapperImage i.callOffset = some i.branch := by cases i <;> decide +kernel

theorem call_cursor (i : Stage) {base : Word} {s : State}
    (pc : s.pc = base + i.offset) :
    (stateArgs i s).pc = base + BitVec.ofNat 64 i.callOffset := by
  have args := prepare_arguments i base s pc
  rw [stateArgs, args.pc, pc, BitVec.add_assoc]
  cases i <;> rfl

theorem entered_addresses (i : Stage) {base : Word} {s : State}
    (pc : s.pc = base + i.offset) :
    (entered i s).pc = (imageAt base i.callee).base ∧
      (entered i s).readReg64 .lr = base + BitVec.ofNat 64 (i.callOffset + 4) := by
  have cursor := call_cursor i pc
  have offset : BitVec.ofNat 64 i.callOffset + BitVec.ofInt 64 (i.delta - i.callOffset) =
      BitVec.ofInt 64 i.delta := by cases i <;> decide +kernel
  rw [entered, Stage.branch, call_state]
  constructor
  · change (stateArgs i s).pc + _ = _
    rw [cursor, BitVec.add_assoc, offset]
    cases i <;> rfl
  · simp (config := {decide := true}) [State.setPC, State.writeReg64, State.readReg64,
      RegFile.write, RegFile.read, cursor, BitVec.ofNat_add, BitVec.add_assoc]

def DispatchTrace (base : Word) (i : Stage) (s : State) (events : List InstructionObservation) : Prop :=
  ∃ prefixEvents, Replay (imageAt base .wrapper) s i.arguments prefixEvents (stateArgs i s) ∧
    events = prefixEvents ++ [instructionObservation i.branch (stateArgs i s)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem stage_dispatch (i : Stage) {base : Word} {s : State}
    (pc : s.pc = base + i.offset) (live : s.status = .Running)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (entered i s) ∧ DispatchTrace base i s events := by
  have args := prepare_arguments i base s pc
  have alive := args.live.trans live
  have start : s.pc = base + BitVec.ofNat 64 i.setupOffset := by
    rw [pc]
    cases i <;> rfl
  obtain ⟨_, replay⟩ := fragment_replay (stage_setup i) start loaded alive
  have allowed := checkStraightLine_permitted (stage_setup i)
  have setup := replay_linked (imageAt := imageAt base) (routine := Image.wrapper) replay allowed
  have stable := replay.keeps_code allowed loaded
  have fit : i.callOffset < 2 ^ 64 := by cases i <;> decide
  have site : (imageAt base .wrapper).fetch (stateArgs i s).pc = some i.branch := by
    have offset : ((stateArgs i s).pc - base).toNat = i.callOffset := by
      rw [call_cursor i pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
    change ((wrapperImage base).readWordOff ((stateArgs i s).pc - base).toNat).bind Arm64.decode = _
    rw [offset]
    exact stage_call i
  have fetched := loaded_fetch_of_fetch stable site
  have after : (entered i s).status = .Running := by
    simpa only [entered, Stage.branch, call_state] using alive
  have allowedBranch : Operation i.branch := .call _
  exact ⟨_, setup.append (.step (imageAt := imageAt base) (routine := Image.wrapper)
    allowedBranch alive site fetched (.nil _ after)), ⟨_, replay, rfl⟩⟩

end Crypto.BlsFpFromBytes64.ARM64
