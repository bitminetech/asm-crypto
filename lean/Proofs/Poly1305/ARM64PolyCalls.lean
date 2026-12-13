import Proofs.Poly1305.ARM64CallSites
import Proofs.Poly1305.ARM64InitEqual
import Proofs.Poly1305.ARM64BlocksEqual
import Proofs.Poly1305.ARM64EmitEqual

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.ChaCha20 (readBytes)

def CallId.resume (id : CallId) (base : Word) : Word :=
  id.site.caller.address base + BitVec.ofNat 64 (id.site.offset + 4)

structure CallReady (base : Word) (id : CallId) (s : Arm64.State) : Prop where
  pc : s.pc = id.site.caller.address base + BitVec.ofNat 64 id.site.offset
  live : s.status = .Running
  source : (id.site.caller.program base).CodeLoaded s.mem
  target : (id.site.callee.program base).CodeLoaded s.mem

structure ReturnedCall (base : Word) (id : CallId) (s out : Arm64.State)
    (events : List InstructionObservation) : Prop where
  replay : LinkedExecution base s events out
  returns : out.pc = id.resume base
  abi : ModeledCPUABI (id.enter s) out
  sp : out.sp = s.sp

structure DecodedCallBody (base : Word) (label : CallId) (entry : Arm64.State)
    (code : List Arm64.Instr) (out : Arm64.State) (events : List InstructionObservation) : Prop where
  pc : (label.enter entry).pc = label.site.callee.address base
  link : (label.enter entry).readReg64 .lr = label.resume base
  body : ∃ inside, events = instructionObservation (.bl label.site.displacement) entry :: inside ∧
    Replay (label.site.callee.program base) (label.enter entry) code inside out

theorem CallId.memory (id : CallId) (s : Arm64.State) : (id.enter s).mem = s.mem := by
  rw [CallId.enter, call_state]
  rfl

theorem CallId.stack (id : CallId) (s : Arm64.State) : (id.enter s).sp = s.sp := by
  rw [CallId.enter, call_state]
  rfl

theorem CallId.statePointer (id : CallId) (s : Arm64.State) : (id.enter s).readReg64 .x0 = s.readReg64 .x0 := by
  rw [CallId.enter, call_state]
  simp (config := {decide := true}) [Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write]

theorem CallId.secondArgument (id : CallId) (s : Arm64.State) : (id.enter s).readReg64 .x1 = s.readReg64 .x1 := by
  rw [CallId.enter, call_state]
  simp (config := {decide := true}) [Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write]

private theorem call_init_image (base : Word) :
    LinkedRoutine.initialize.program base = initImage (LinkedRoutine.initialize.address base) := rfl

theorem init_call {base : Word} (id : CallId) (s : Arm64.State) (caller : CallReady base id s)
    (kind : id.site.callee = .initialize) (entry : InitMemory (id.enter s)) :
    ∃ out events, ReturnedCall base id s out events ∧ events.length = 1 + initProgram.length ∧
      out.mem = initStateMemory s.mem (s.readReg64 .x1) (readKeyWords s.mem (s.readReg64 .x0)) ∧
      DecodedCallBody base id s initProgram out events := by
  let called := id.enter s
  obtain ⟨begin, pc, link, sp, mem⟩ := id.fetched s caller.pc caller.source caller.live
  have code : (initImage (LinkedRoutine.initialize.address base)).CodeLoaded called.mem := by
    rw [mem, ← call_init_image]
    simpa only [kind] using caller.target
  have arrived : called.pc = LinkedRoutine.initialize.address base := by rwa [kind] at pc
  obtain ⟨body, run⟩ := init_replay called entry code arrived begin.final_running
  have actual : Replay (LinkedRoutine.initialize.program base) called initProgram body
      ((initialized called).setPC (called.readReg64 .lr)) := run
  have linked := actual.linked (routine := .initialize) (checkStraightLine_permitted init_image_checked)
  let out := (initialized called).setPC (called.readReg64 .lr)
  have abi := init_abi called
  refine ⟨out, _, ⟨begin.append linked, link, abi, abi.stack.trans sp⟩, ?_, ?_, ?_⟩
  · simp [run.event_count, Nat.add_comm]
  · change ((initialized called).setPC (called.readReg64 .lr)).mem = _
    rw [← init_execute called entry, init_memory called entry]
    simp only [called, id.memory, id.statePointer, id.secondArgument]
  · refine ⟨pc, link, body, rfl, ?_⟩
    simpa only [kind] using actual

theorem blocks_call {base : Word} (id : CallId) (s : Arm64.State) (caller : CallReady base id s)
    (kind : id.site.callee = .absorb) (pad : Bool) (entry : BlocksEntry (id.enter s) pad) :
    ∃ out events, ReturnedCall base id s out events ∧
      events.length ≤ 90 * blocksInputCount (id.enter s) + 13 ∧ BlocksSerial (id.enter s) out pad ∧
      DecodedCallBody base id s (blocksPath (blocksInputCount (id.enter s))) out events := by
  let called := id.enter s
  obtain ⟨begin, pc, link, sp, mem⟩ := id.fetched s caller.pc caller.source caller.live
  have code : (blocksImage (LinkedRoutine.absorb.address base)).CodeLoaded called.mem := by
    rw [mem]
    simpa only [kind, LinkedRoutine.program, LinkedRoutine.bytes] using caller.target
  have arrived : called.pc = LinkedRoutine.absorb.address base := by rwa [kind] at pc
  obtain ⟨out, body, run, result⟩ := run_blocks called pad arrived code begin.final_running entry
  have actual : Replay (LinkedRoutine.absorb.program base) called (blocksPath (blocksInputCount called)) body out := run
  have linked := actual.linked (routine := .absorb) (blocks_path_allowed _)
  refine ⟨out, _, ⟨begin.append linked, result.returns.trans link, blocks_abi run result.stack, result.stack.trans sp⟩, ?_, result, ?_⟩
  · have bound := blocks_path_bound (blocksInputCount (id.enter s))
    simp only [List.singleton_append, List.length_cons, run.event_count, called]
    omega
  · refine ⟨pc, link, body, rfl, ?_⟩
    simpa only [kind] using actual

theorem emit_call {base : Word} (id : CallId) (s : Arm64.State) (caller : CallReady base id s)
    (kind : id.site.callee = .emit) (entry : EmitMemory (id.enter s))
    (reduced : stateAccumulator s.mem (s.readReg64 .x0) < 2 * modulus) :
    ∃ out events, ReturnedCall base id s out events ∧ events.length = 15 ∧
      readBytes out.mem (s.readReg64 .x1) 16 =
        EthLib.Base.ByteOrder.toLE 16 (stateAccumulator s.mem (s.readReg64 .x0) % modulus +
          stateAddend s.mem (s.readReg64 .x0)) ∧
      (∀ p, 16 ≤ (p - s.readReg64 .x1).toNat → out.mem.cells p = s.mem.cells p) ∧
      DecodedCallBody base id s emitProgram out events := by
  let called := id.enter s
  obtain ⟨begin, pc, link, sp, mem⟩ := id.fetched s caller.pc caller.source caller.live
  have code : (emitImage (LinkedRoutine.emit.address base)).CodeLoaded called.mem := by
    rw [mem]
    simpa only [kind, LinkedRoutine.program, LinkedRoutine.bytes] using caller.target
  have arrived : called.pc = LinkedRoutine.emit.address base := by rwa [kind] at pc
  obtain ⟨body, run⟩ := emit_replay called entry code arrived begin.final_running
  let out := runDecoded emitProgram called
  have actual : Replay (LinkedRoutine.emit.program base) called emitProgram body out := run
  have linked := actual.linked (routine := .emit) (checkStraightLine_permitted emit_image_checked)
  have abi := emit_abi run (fun _ seen => seen)
  have result := emit_execute called entry
  let tag := s.readReg64 .x1
  let words := tagWords s.mem (s.readReg64 .x0)
  let digit : Nat → Word := fun i => if i = 0 then words.1 else words.2
  have content : out.mem = writeWords s.mem tag digit 2 := by
    change (runDecoded emitProgram called).mem = _
    rw [result.1]
    simp only [called, id.memory, id.secondArgument, writeWords, digit, tag, words, emitTag, tagWords, id.statePointer,
      Nat.reduceMul, if_pos rfl, if_neg (by decide : ¬1 = 0), BitVec.add_zero]
  have readback (i : Nat) (hi : i < 2) : out.mem.read64 (tag + BitVec.ofNat 64 (8 * i)) = digit i := by
    rw [content]
    exact writeWords_word _ _ _ 2 i hi (by decide)
  refine ⟨out, _, ⟨begin.append linked, result.2.1.trans link, abi, abi.stack.trans sp⟩, ?_, ?_, ?_, ?_⟩
  · simp only [List.singleton_append, List.length_cons, run.event_count]
    decide +kernel
  · exact tag_reference _ _ _ _ (by simpa [digit] using readback 0 (by decide))
      (by simpa [digit] using readback 1 (by decide)) reduced
  · intro p away
    rw [content]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 2 p away
  · refine ⟨pc, link, body, rfl, ?_⟩
    simpa only [kind] using actual

end Crypto.Poly1305.ARM64
