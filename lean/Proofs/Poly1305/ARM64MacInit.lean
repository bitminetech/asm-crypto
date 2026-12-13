import Proofs.Poly1305.ARM64MacStart

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside writeWords_canRead writeWords_canWrite read64_eq_of_cells)
open Crypto.ChaCha20 (readBytes)

theorem CallId.gpr (id : CallId) (s : Arm64.State) (r : BitVec 5) (other : r ≠ 30#5) :
    (id.enter s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [CallId.enter, call_state]
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
    other]

theorem ReturnedCall.keeps_gpr {base : Word} {id : CallId} {s out : Arm64.State} {events : List InstructionObservation}
    (call : ReturnedCall base id s out events) (i : Fin 13)
    (other : BitVec.ofNat 5 (18 + i.val) ≠ 30#5) :
    out.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) = s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) := by
  exact (congrFun call.abi.nonvolatile i).trans (id.gpr s _ other)

theorem frame_untouched (s : Arm64.State) (p : Word) (outside : 208 ≤ (p - (macStackRegion s).base).toNat) :
    (frameMem s 96#64).cells p = s.mem.cells p := by
  unfold frameMem
  rw [save_base]
  apply writeWords_outside
  rw [Crypto.HMACSHA256.copy_offset_distance _ _ 112 (Nat.le_trans (by decide : 112 ≤ 208) outside)]
  omega

private theorem initialized_key {base : Word} (call : MacInvocation base) :
    readKeyWords (frameMem call.cpu 96#64) (macKeyRegion call.cpu).base =
      readKeyWords call.cpu.mem (macKeyRegion call.cpu).base := by
  have word (i : Nat) (hi : i + 8 ≤ 32) :
      (frameMem call.cpu 96#64).read64 ((macKeyRegion call.cpu).base + BitVec.ofNat 64 i) =
        call.cpu.mem.read64 ((macKeyRegion call.cpu).base + BitVec.ofNat 64 i) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply frame_untouched
    apply caller_outside_delta _ call.stackExtent
    intro onStack
    have inKey := caller_region_contains_offset _ call.keyExtent (i + j.val) (by
      change i + j.val < 32
      have := j.isLt
      omega)
    exact call.stackKey _ ⟨onStack, inKey⟩
  have zero : (frameMem call.cpu 96#64).read64 (macKeyRegion call.cpu).base =
      call.cpu.mem.read64 (macKeyRegion call.cpu).base := by
    simpa using word 0 (by decide)
  unfold readKeyWords
  rw [zero, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

def macInitialMemory {base : Word} (call : MacInvocation base) : Arm64.Memory :=
  initStateMemory (frameMem call.cpu 96#64) (macWorkspace call.cpu)
    (readKeyWords call.cpu.mem (macKeyRegion call.cpu).base)

structure MacInitialized (base : Word) (call : MacInvocation base) (u : Arm64.State) : Prop where
  pc : u.pc = LinkedRoutine.authenticate.address base + 64#64
  live : u.status = .Running
  sp : u.sp = macWorkspace call.cpu
  tag : u.readReg64 .x21 = (macTagRegion call.cpu).base
  source : u.readReg64 .x20 = (macPayloadRegion call.cpu call.message).base
  count : u.readReg64 .x22 = BitVec.ofNat 64 call.message.bytes.size
  memory : u.mem = macInitialMemory call

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6500000 in
theorem mac_initialize {base : Word} (call : MacInvocation base) :
    ∃ u events, LinkedExecution base call.cpu events u ∧ events.length = 36 ∧ MacInitialized base call u ∧
      ∃ init, HelperTrace base .macInit (initArgs base call.traceInput) init ∧ events = startEvents call.traceInput ++ init := by
  obtain ⟨header, first, begin, firstLength, shape, startTrace⟩ := mac_start call
  let id := CallId.macInit
  have site : CallReady base id header := by
    refine ⟨shape.pc, shape.live, ?_, ?_⟩
    · exact begin.keeps_code _ (call.code .authenticate (by simp [macRoutines]))
    · exact begin.keeps_code _ (call.code .initialize (by simp [macRoutines]))
  have argument : InitMemory (id.enter header) := by
    constructor
    · intro i hi
      rw [id.memory, id.statePointer, shape.initKey, shape.memory, frameMem]
      apply writeWords_canRead
      exact caller_region_read _ _ call.keyExtent call.keyRead (i * 8) 8 (by change i * 8 + 8 ≤ 32; omega)
    · intro i hi
      rw [id.memory, id.secondArgument, shape.initState, shape.memory, frameMem, writeWords_canWrite,
        workspace_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact call.stack_canWrite (16 + i * 8) 8 (by omega)
  obtain ⟨out, next, run, nextLength, mem, body⟩ := init_call id header site rfl argument
  have third := run.keeps_gpr ⟨3, by decide⟩ (by decide)
  have second := run.keeps_gpr ⟨2, by decide⟩ (by decide)
  have fourth := run.keeps_gpr ⟨4, by decide⟩ (by decide)
  refine ⟨out, first ++ next, begin.append run.replay, ?_, ⟨run.returns, run.replay.final_running, run.sp.trans shape.sp,
    third.trans shape.tag, second.trans shape.source, fourth.trans shape.count, ?_⟩,
    ⟨next, body.init_trace site rfl shape.sp shape.initState shape.initKey, by rw [startTrace]⟩⟩
  · rw [List.length_append, firstLength, nextLength]
    decide +kernel
  · rw [mem, shape.initKey, shape.initState, shape.memory, initialized_key]
    rfl

end Crypto.Poly1305.ARM64
