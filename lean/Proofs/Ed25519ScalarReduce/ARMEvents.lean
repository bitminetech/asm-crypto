import Proofs.Ed25519ScalarReduce.ARMReturn
import Proofs.HMACSHA256.ARM64Ranges

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (replay_linked)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted decodeAt fragment_replay)

theorem replay_observations {img : Arm64.Program} {s out : Arm64.State} {ops : List Arm64.Instr}
    {events : List InstructionObservation} (run : Replay img s ops events out) :
    events = decodedEvents ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => exact congrArg (_ :: ·) ih

theorem entry_events_replay {base : Addr} {s : Arm64.State} {off : Nat} {ops : List Arm64.Instr}
    (checked : checkStraightLine program off ops = true)
    (cursor : s.pc = base + BitVec.ofNat 64 off)
    (loaded : (program base).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedRun base s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨_, replay⟩ := fragment_replay (bytes := ScalarReduceImage.ARM64.instructions) checked cursor loaded live
  rw [← replay_observations replay]
  exact replay_linked (routine := Text.entry) replay (checkStraightLine_permitted checked)

def multiplyEvents (s : Arm64.State) (delta : Addr) :=
  instructionObservation (.bl delta) s :: decodedEvents ScalarMul.ARM64.code (linkedBranch s delta)

def addEvents (s : Arm64.State) (delta : Addr) :=
  instructionObservation (.bl delta) s :: decodedEvents Crypto.Ed25519.ScalarAdd.ARM64.code (linkedBranch s delta)

theorem multiply_events_replay {base : Addr} {s : Arm64.State} {off : Nat}
    (cursor : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt program off = some (.bl (mulDelta - BitVec.ofNat 64 off)))
    (loadEntry : (program base).CodeLoaded s.mem)
    (loadMultiply : (Text.program base .multiply).CodeLoaded s.mem)
    (live : s.status = .Running)
    (input : MulInputs (linkedBranch s (mulDelta - BitVec.ofNat 64 off))) :
    let delta := mulDelta - BitVec.ofNat 64 off
    LinkedRun base s (multiplyEvents s delta) (ScalarMul.ARM64.execute (linkedBranch s delta)) := by
  obtain ⟨_, path, replay, _, _, _, _, _⟩ := multiply_call cursor fits decoded loadEntry loadMultiply live input
  simpa only [replay_observations replay, multiplyEvents] using path

theorem add_events_replay {base : Addr} {s : Arm64.State} {off : Nat}
    (cursor : s.pc = base + BitVec.ofNat 64 off) (fits : off < 2 ^ 64)
    (decoded : decodeAt program off = some (.bl (addDelta - BitVec.ofNat 64 off)))
    (loadEntry : (program base).CodeLoaded s.mem)
    (loadAddition : (Text.program base .addition).CodeLoaded s.mem)
    (live : s.status = .Running)
    (input : Crypto.Ed25519.ScalarAdd.ARM64.Access (linkedBranch s (addDelta - BitVec.ofNat 64 off))) :
    let delta := addDelta - BitVec.ofNat 64 off
    LinkedRun base s (addEvents s delta) (Crypto.Ed25519.ScalarAdd.ARM64.execute (linkedBranch s delta)) := by
  obtain ⟨_, path, replay, _, _, _, _, _⟩ := addition_call cursor fits decoded loadEntry loadAddition live input
  simpa only [replay_observations replay, addEvents] using path

def firstEvents (s : Arm64.State) :=
  decodedEvents (setup ++ mulLowerArgs) s ++ multiplyEvents (beforeFirstMultiply s) firstDisplacement

def upperEvents (s : Arm64.State) :=
  firstEvents s ++ decodedEvents mulUpperArgs (afterFirstMultiply s) ++
    multiplyEvents (beforeUpperMultiply s) upperDisplacement

def additionEvents (s : Arm64.State) :=
  upperEvents s ++ decodedEvents addArgs (afterUpperMultiply s) ++
    addEvents (beforeAddition s) additionDisplacement

def finalEvents (s : Arm64.State) :=
  additionEvents s ++ decodedEvents finalArgs (afterAddition s) ++
    multiplyEvents (beforeFinalMultiply s) finalDisplacement

def wholeEvents (s : Arm64.State) := finalEvents s ++ decodedEvents release (afterFinalMultiply s)

theorem Invocation.first_exact_events {base : Addr} (call : Invocation base) :
    LinkedRun base call.cpu (firstEvents call.cpu) (afterFirstMultiply call.cpu) := by
  obtain ⟨_, _, _, _, _, _, _, pc, _, live⟩ := call.first_arguments
  have entry : call.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using call.entry
  have ready : (runDecoded (setup ++ mulLowerArgs) call.cpu).status = .Running := by
    rw [first_prefix]
    exact live
  have top := entry_events_replay sites.1 entry (call.code .entry) ready
  rw [first_prefix] at top
  have body := multiply_events_replay (off := 108) pc (by decide) sites.2.1
    (top.keeps_code (call.code .entry)) (top.keeps_code (call.code .multiply)) live call.first_mul_inputs
  exact top.append body

theorem Invocation.upper_exact_events {base : Addr} (call : Invocation base) :
    LinkedRun base call.cpu (upperEvents call.cpu) (afterUpperMultiply call.cpu) := by
  obtain ⟨_, _, _, _, _, _, resume, _, _⟩ := call.first_native_call
  obtain ⟨_, _, _, cursor, live, _, _⟩ := call.upper_cursor
  have first := call.first_exact_events
  have ready : (runDecoded mulUpperArgs (afterFirstMultiply call.cpu)).status = .Running := live
  have mid := entry_events_replay (off := 112) sites.2.2.1 resume
    (first.keeps_code (call.code .entry)) ready
  have advanced := first.append mid
  have body := multiply_events_replay (off := 128) cursor (by decide) sites.2.2.2.1
    (advanced.keeps_code (call.code .entry)) (advanced.keeps_code (call.code .multiply)) live call.upper_mul_inputs
  exact advanced.append body

theorem Invocation.addition_exact_events {base : Addr} (call : Invocation base) :
    LinkedRun base call.cpu (additionEvents call.cpu) (afterAddition call.cpu) := by
  obtain ⟨_, _, _, _, _, _, _, resume, _, _⟩ := call.upper_native_call
  obtain ⟨_, _, _, _, _, _, cursor, live, _, _⟩ := call.addition_cursor
  have first := call.upper_exact_events
  have ready : (runDecoded addArgs (afterUpperMultiply call.cpu)).status = .Running := live
  have mid := entry_events_replay (off := 132) sites.2.2.2.2.1 resume
    (first.keeps_code (call.code .entry)) ready
  have advanced := first.append mid
  have body := add_events_replay (off := 148) cursor (by decide) sites.2.2.2.2.2.1
    (advanced.keeps_code (call.code .entry)) (advanced.keeps_code (call.code .addition)) live call.addition_inputs
  exact advanced.append body

theorem Invocation.final_exact_events {base : Addr} (call : Invocation base) :
    LinkedRun base call.cpu (finalEvents call.cpu) (afterFinalMultiply call.cpu) := by
  obtain ⟨_, _, _, resume, _, _⟩ := call.addition_native_call
  obtain ⟨_, _, _, cursor, live⟩ := call.final_cursor
  have first := call.addition_exact_events
  have ready : (runDecoded finalArgs (afterAddition call.cpu)).status = .Running := live
  have mid := entry_events_replay (off := 152) sites.2.2.2.2.2.2.1 resume
    (first.keeps_code (call.code .entry)) ready
  have advanced := first.append mid
  have body := multiply_events_replay (off := 188) cursor (by decide) sites.2.2.2.2.2.2.2.1
    (advanced.keeps_code (call.code .entry)) (advanced.keeps_code (call.code .multiply)) live call.final_inputs
  exact advanced.append body

theorem Invocation.whole_exact_events {base : Addr} (call : Invocation base) :
    LinkedRun base call.cpu (wholeEvents call.cpu) (returned call.cpu) := by
  obtain ⟨_, _, _, resume, _, _⟩ := call.final_native_call
  have ready : (runDecoded release (afterFinalMultiply call.cpu)).status = .Running := call.return_facts.1.status
  have first := call.final_exact_events
  have finish := entry_events_replay (off := 192) sites.2.2.2.2.2.2.2.2 resume
    (first.keeps_code (call.code .entry)) ready
  exact first.append finish

theorem whole_event_count (s : Arm64.State) : (wholeEvents s).length = 753 := by
  simp only [wholeEvents, finalEvents, additionEvents, upperEvents, firstEvents, multiplyEvents, addEvents,
    List.length_append, List.length_cons, Crypto.HMACSHA256.ARM64.decodedEvents_length,
    ScalarMul.ARM64.checkedCode.1, Crypto.Ed25519.ScalarAdd.ARM64.verified_code.1]
  decide +kernel

end Crypto.Ed25519.ScalarReduce.ARM64
