import Proofs.Poly1305.ARM64AeadSeal

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem restoreState restoreRegs restored_register stack_mask decodedEvents decodedEvents_append frameReturnEvents restore_code_events)
open Crypto.Reference (ChaCha20AeadResult ByteList)
open Crypto.ChaCha20.ARM64 (execute)

theorem aead_return_checked (mode : AeadMode) :
    checkStraightLine (routineImage (aeadRoutine mode).bytes) (if mode = .seal then 276 else 304) (callerLeave 160) = true := by
  cases mode <;> decide +kernel

structure AeadSerial {base mode} (call : AeadInvocation base mode) (out : Arm64.State) : Prop where
  running : out.status = .Running
  returns : out.pc = call.cpu.readReg64 .lr
  stack : out.sp = call.cpu.sp
  saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = call.cpu.readReg64 (savedRegister i.val)
  status : (aeadReference call).status = some (out.readReg64 .x0).toNat
  output : ∀ value, (aeadReference call).output = some value →
    value.WellFormed ∧ EncodedByteList out.mem (call.cpu.readReg64 .x4) value
  frame : ∀ p, 448 ≤ (p - (aeadStack call.cpu).base).toNat →
    aeadResultExtent (aeadReference call) ≤ (p - call.cpu.readReg64 .x4).toNat →
    out.mem.cells p = call.cpu.mem.cells p

def aeadLeaveEvents {base mode} (call : AeadInvocation base mode) : List InstructionObservation :=
  let pc := (aeadRoutine mode).address base + aeadFinishOffset mode
  let sp := aeadWorkspace call.cpu
  let saved := call.cpu.sp - 96#64
  ⟨pc, pc + 4#64, sp, saved, []⟩ :: frameReturnEvents (pc + 4#64) saved 96#64 (call.cpu.readReg64 .lr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem aead_return {base mode s first} (call : AeadInvocation base mode)
    (prior : AeadReplay base call.cpu first s) (ready : AeadExitReady call s) :
    ∃ out events, AeadReplay base call.cpu (first ++ events) out ∧ events.length = 8 ∧ AeadSerial call out ∧ events = aeadLeaveEvents call := by
  let released := releaseLocals s 160
  have address : released.sp = call.cpu.sp - 96#64 := by
    have localSP : released.sp = s.sp + 160#64 := rfl
    rw [localSP, ready.stack, aeadWorkspace]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have frameAlign : ((s.sp + (160#12).zeroExtend 64) &&& 15#64 == 0#64) = true := by
    change (released.sp &&& 15#64 == 0#64) = true
    rw [address, beq_iff_eq]
    exact stack_mask _ (aead_frame_aligned _ call.stackAlign 96 (by decide))
  have read (i : Fin 12) :
      s.mem.canRead (s.sp + (160#12).zeroExtend 64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change s.mem.canRead (released.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true
    rw [address, aead_saved_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact prior.keeps_read _ _ (call.stack_canRead (352 + 8 * i.val) 8 (by have := i.isLt; omega))
  let out := runDecoded (callerLeave 160) s
  have result : out = restoreState released 96#64 := leave_caller _ _ frameAlign read
  have live : out.status = .Running := by rw [result]; exact ready.live
  have pc : s.pc = (aeadRoutine mode).address base + BitVec.ofNat 64 (if mode = .seal then 276 else 304) := by
    cases mode <;> exact ready.pc
  obtain ⟨events, run, trace⟩ := prior.fragment (r := aeadRoutine mode) (aead_return_checked mode) pc
    (call.code _ (by simp [aeadRoutines])) live
  have keepsX0 : out.readReg64 .x0 = s.readReg64 .x0 := by
    rw [result]
    simp (config := {decide := true}) [restoreState, restoreRegs, released, releaseLocals, Arm64.State.setPC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x23, Arm64.Reg.x24, Arm64.Reg.x25,
      Arm64.Reg.x26, Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.x29, Arm64.Reg.lr] <;> rfl
  have memory : out.mem = s.mem := by rw [result]; rfl
  refine ⟨out, events, run, trace.event_count, ⟨live, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [result]
    change s.mem.read64 (released.sp + 8#64) = _
    rw [address]
    exact ready.saved ⟨1, by decide⟩
  · rw [result]
    change released.sp + 96#64 = _
    rw [address, BitVec.sub_add_cancel]
  · intro i
    rw [result, restored_register, address]
    exact ready.saved i
  · rw [keepsX0]
    exact ready.status
  · intro bytes h
    rw [memory]
    exact ready.output bytes h
  · intro p e h
    rw [memory]
    exact ready.frame p e h
  · have liveFrame : released.spAligned = true := by exact frameAlign
    have access (i : Fin 12) : released.mem.canRead (released.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := read i
    have endPC : released.pc = s.pc + 4#64 := rfl
    have link : released.mem.read64 (released.sp + 8#64) = call.cpu.readReg64 .lr := by
      change s.mem.read64 (released.sp + 8#64) = _
      rw [address]
      exact ready.saved ⟨1, by decide⟩
    have e := trace.decoded_events
    change events = instructionObservation (addImm .sp .sp 160) s ::
      decodedEvents (Crypto.HMACSHA256.ARM64.restoreCode 96#64) (execute (addImm .sp .sp 160) s) at e
    rw [release_locals] at e
    rw [e, restore_code_events released _ liveFrame access, link, endPC, address, aeadLeaveEvents]
    have head : instructionObservation (addImm .sp .sp 160) s =
        ⟨s.pc, s.pc + 4#64, s.sp, released.sp, []⟩ := by
      change InstructionObservation.mk s.pc (execute (addImm .sp .sp 160) s).pc s.sp
        (execute (addImm .sp .sp 160) s).sp [] = _
      rw [release_locals]
      rfl
    rw [head, address, ready.stack]
    cases mode <;> rw [pc] <;> rfl

private theorem gates_fail_reference {base mode} (call : AeadInvocation base mode) {status : Nat}
    (failed : gatesRead mode call.text.bytes.size call.capacity = some status) :
    (aeadReference call).status = some status ∧ (aeadReference call).output = none := by
  by_cases short : mode = .openPacket ∧ call.text.bytes.size < 16
  · have n : 6 = status := by simpa [gatesRead, short] using failed
    obtain ⟨rfl, small⟩ := short
    rw [aeadReference, AeadMode.reference, Crypto.Reference.chacha20_open_short _ _ _ _ _ small, ← n]
    exact ⟨rfl, rfl⟩
  · have tag : mode.hasTag call.text.bytes := by
      intro kind
      exact Nat.le_of_not_lt (fun h => short ⟨kind, h⟩)
    have n : (if mode = .seal then call.text.bytes.size else call.text.bytes.size - 16) =
        mode.ciphertextSize call.text.bytes := by cases mode <;> rfl
    rw [gatesRead, if_neg short, n, ← AeadMode.required] at failed
    by_cases small : call.capacity < mode.required call.text.bytes
    · have eq : 1 = status := by simpa [small] using failed
      rw [aeadReference, AeadMode.reference_small _ _ _ _ _ _ tag small, ← eq]
      exact ⟨rfl, rfl⟩
    · rw [if_neg small] at failed
      contradiction

theorem rejected_gates {base mode s} (call : AeadInvocation base mode) (ready : GateState base mode call s)
    {status : Nat} (failure : gatesRead mode call.text.bytes.size call.capacity = some status) :
    AeadExitReady call s := by
  have reference := gates_fail_reference call failure
  refine ⟨?_, ready.sp, ready.live, ?_, ?_, ?_, ?_⟩
  · have pc := ready.pc
    rw [failure] at pc
    exact pc
  · have tagCode : status = 1 ∨ status = 6 := by
      by_cases short : mode = .openPacket ∧ call.text.bytes.size < 16
      · exact Or.inr (by simpa [gatesRead, short] using failure.symm)
      · unfold gatesRead at failure
        rw [if_neg short] at failure
        by_cases small : call.capacity < mode.minimumCapacity +
            (if mode = .seal then call.text.bytes.size else call.text.bytes.size - 16)
        · exact Or.inl (by simpa [small] using failure.symm)
        · simp [small] at failure
    rw [ready.status status failure, reference.1]
    rcases tagCode with rfl | rfl <;> rfl
  · intro value h
    rw [reference.2] at h
    contradiction
  · intro p outside _
    rw [ready.memory]
    exact aead_frame_untouched _ _ outside
  · intro i
    rw [ready.memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ 12 i.val i.isLt (by decide)

end Crypto.Poly1305.ARM64
