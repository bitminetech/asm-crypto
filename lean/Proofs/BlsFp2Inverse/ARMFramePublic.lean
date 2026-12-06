import Proofs.BlsFp2Inverse.ARMSerial
import Proofs.BlsFp2Inverse.ARMInversePublic

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm subImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)

def frameEnterEvents (pc sp : Address) : List InstructionObservation :=
  let save := sp - 32#64
  let localsSP := sp - 128#64
  [⟨pc, pc + 4#64, sp, save, [⟨true, save, 8⟩, ⟨true, save + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, save, save, []⟩,
   ⟨pc + 8#64, pc + 12#64, save, save, [⟨true, save + 16#64, 8⟩, ⟨true, save + 24#64, 8⟩]⟩,
   ⟨pc + 12#64, pc + 16#64, save, localsSP, []⟩,
   ⟨pc + 16#64, pc + 20#64, localsSP, localsSP, []⟩,
   ⟨pc + 20#64, pc + 24#64, localsSP, localsSP, []⟩]

def frameLeaveEvents (pc sp link : Address) : List InstructionObservation :=
  let save := sp + 96#64
  let total := sp + 128#64
  [⟨pc, pc + 4#64, sp, sp, []⟩,
   ⟨pc + 4#64, pc + 8#64, sp, save, []⟩,
   ⟨pc + 8#64, pc + 12#64, save, save, [⟨false, save + 16#64, 8⟩, ⟨false, save + 24#64, 8⟩]⟩,
   ⟨pc + 12#64, pc + 16#64, save, total, [⟨false, save, 8⟩, ⟨false, save + 8#64, 8⟩]⟩,
   ⟨pc + 16#64, link, total, total, []⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem enter_events (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 32#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 4, s.mem.canWrite (s.sp - 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents enter s = frameEnterEvents s.pc s.sp := by
  have currentAlign : s.sp &&& 15#64 = 0#64 := by simpa [State.spAligned] using aligned
  have savedAlign : s.sp + 18446744073709551584#64 &&& 15#64 = 0#64 := by
    simpa only [BitVec.sub_eq_add_neg, show -32#64 = 18446744073709551584#64 from rfl] using frameAligned
  have w0 : s.mem.canWrite (s.sp + 18446744073709551584#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨0, by decide⟩
  have w1 : s.mem.canWrite (s.sp + 18446744073709551592#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨1, by decide⟩
  have w2 : s.mem.canWrite (s.sp + 18446744073709551600#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨2, by decide⟩
  have w3 : s.mem.canWrite (s.sp + 18446744073709551608#64) 8 = true := by
    simpa [BitVec.sub_eq_add_neg, BitVec.add_assoc] using writable ⟨3, by decide⟩
  have allocate :
      (AddWithCarry64 (s.sp + 18446744073709551584#64) 18446744073709551519#64 true).1 =
        s.sp + 18446744073709551488#64 := by
    have sub : (AddWithCarry64 (s.sp + 18446744073709551584#64) 18446744073709551519#64 true).1 =
        s.sp + 18446744073709551584#64 - 96#64 := addWithCarry64_sub _ 96#64
    rw [sub]
    bv_omega
  simp (config := {decide := true, maxDischargeDepth := 64}) [decodedEvents, enter, frameEnterEvents,
    instructionObservation, dataAccesses, execInstWithSvc, execStp, execAddSubImm,
    evalAddSub, execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.setMem, State.setPC, State.advancePC, RegFile.read,
    RegFile.write, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.writeSized, State.spAligned, currentAlign, savedAlign, canWrite_write64, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, addWithCarry64_add, allocate, Reg.x0, Reg.x1, Reg.x19, Reg.x20, Reg.x29,
    Reg.lr, addImm, subImm, move, w0, w1, w2, w3]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
set_option linter.unusedSimpArgs false in
theorem leave_events (s : State) (aligned : released s &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 4, s.mem.canRead (released s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents leave s = frameLeaveEvents s.pc s.sp (s.mem.read64 (released s + 8#64)) := by
  have r0 : s.mem.canRead (s.sp + 96#64) 8 = true := by
    simpa [released, BitVec.add_assoc] using readable ⟨0, by decide⟩
  have r1 : s.mem.canRead (s.sp + 104#64) 8 = true := by
    simpa [released, BitVec.add_assoc] using readable ⟨1, by decide⟩
  have r2 : s.mem.canRead (s.sp + 112#64) 8 = true := by
    simpa [released, BitVec.add_assoc] using readable ⟨2, by decide⟩
  have r3 : s.mem.canRead (s.sp + 120#64) 8 = true := by
    simpa [released, BitVec.add_assoc] using readable ⟨3, by decide⟩
  unfold released at aligned
  simp (config := {decide := true, maxDischargeDepth := 64}) [decodedEvents, leave, frameLeaveEvents,
    instructionObservation, dataAccesses, released, execInstWithSvc, execAddSubImm, evalAddSub, execLdp,
    State.writeReg, execMoveWide, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.readSized, State.readReg, State.readReg64, State.writeReg64, State.advancePC,
    State.setPC, State.spAligned, Reg.x19, Reg.x20, Reg.x29, Reg.lr, Reg.x0, RegFile.read, RegFile.write,
    addImm, addWithCarry64_add, BitVec.add_assoc, aligned, r0, r1, r2, r3]

theorem start_with_trace {base : Address} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (frameEnterEvents base c.cpu.sp) (captured c.cpu) ∧
      Captured c.cpu (captured c.cpu) ∧ CallContext c (captured c.cpu) := by
  obtain ⟨_, _, facts, ctx⟩ := start_body c
  have aligned := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 32#64 (eq_of_beq c.alignedSP) (by decide)
  have writes (i : Fin 4) :
      c.cpu.mem.canWrite (c.cpu.sp - 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [← saved_frame_base]
    exact caller_region_write _ _ (saved_frame_valid c)
      (fun p inside => c.writeStack p (saved_frame_inside c p inside)) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨trace, replay, run⟩ := wrapper_fragment enter_checked pc (c.loaded .wrapper) (facts.live.trans c.live)
  rw [replay.decoded_events, enter_events _ c.alignedSP aligned writes, c.pc] at run
  exact ⟨run, facts, ctx⟩

theorem return_with_trace {base : Address} (c : Invocation base) {s : State}
    (ptr : Pointers c.cpu s) (ctx : CallContext c s)
    (pc : s.pc = base + 128#64) (live : s.status = .Running)
    (savedLink : s.mem.read64 (released s + 8#64) = c.cpu.readReg64 .lr) :
    LinkedExecution (imageAt base) s (frameLeaveEvents (base + 128#64)
      (layout c.cpu).temporary (c.cpu.readReg64 .lr)) (returned s) := by
  have aligned : released s &&& 15#64 = 0#64 := by
    rw [released_address ptr, saved_frame_base]
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) (by decide)
  have readable (i : Fin 4) : s.mem.canRead (released s + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [released_address ptr]
    exact caller_region_read _ _ (saved_frame_valid c)
      (fun p h => ctx.read p (c.readStack p (saved_frame_inside c p h))) _ _
      (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  have effect := leave_effect s aligned readable
  have running : (runDecoded leave s).status = .Running := by rw [effect]; exact live
  obtain ⟨_, replay, run⟩ := wrapper_fragment leave_checked pc (ctx.loaded .wrapper) running
  rw [replay.decoded_events, leave_events s aligned readable, pc, ptr.stack, savedLink, effect] at run
  exact run

end Crypto.BlsFp2Inverse.ARM64
