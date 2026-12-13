import Proofs.KzgShiftVals.ARMChild

set_option autoImplicit false
set_option maxRecDepth 16000

namespace Crypto.Kzg.ShiftVals.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses addWithCarry64_add
  caller_region_read caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords decodedEvents)

def temporary (s : State) : Region := ⟨s.sp + 32#64, 32⟩

def localTemporary (s : State) : Region := ⟨(frameArea s).base + 32#64, 32⟩

theorem temporary_valid {base : Word} (c : Invocation base) : (localTemporary c.cpu).Valid :=
  Crypto.HMACSHA256.regionSlice_valid (frameArea c.cpu) 32 32 c.frame_valid (by change 64 ≤ 160; decide)

theorem temporary_inside {base : Word} (c : Invocation base) (p : Word)
    (inTemporary : (localTemporary c.cpu).Contains p) : (frameArea c.cpu).Contains p :=
  Crypto.HMACSHA256.regionSlice_inside (frameArea c.cpu) 32 32 c.frame_valid
    (by change 64 ≤ 160; decide) p inTemporary

theorem temporary_disjoint {base : Word} (c : Invocation base) :
    (localTemporary c.cpu).Disjoint (localPower c.cpu) := by
  rw [← local_slice]
  exact fun p h => Crypto.HMACSHA256.regionSlices_disjoint (frameArea c.cpu) 0 32 32 32
    c.frame_valid (by decide) (by change 64 ≤ 160; decide) p ⟨h.2, h.1⟩

theorem temporary_saves {base : Word} (c : Invocation base) :
    (localTemporary c.cpu).Disjoint (savedArea c.cpu) := by
  rw [← saved_slice]
  exact Crypto.HMACSHA256.regionSlices_disjoint (frameArea c.cpu) 32 32 64 96
    c.frame_valid (by decide) (by change 160 ≤ 160; decide)

theorem temporary_aligned {base : Word} (c : Invocation base) : (frameArea c.cpu).base.toNat % 16 = 0 :=
  Crypto.HMACSHA256.stackRegion_aligned c.cpu.sp 160 c.stackAligned (by decide) c.stackSpace

theorem temporary_readable {base : Word} {c : Invocation base} {m : Memory}
    (frame : MemoryChange c.cpu.mem m (scope base c.cpu c.n).exclusive) :
    Readable m (localTemporary c.cpu) :=
  ⟨temporary_valid c, Nat.le_refl _, fun p h => frame.readings p 1 (c.stackReadable p (temporary_inside c p h))⟩

theorem temporary_writable {base : Word} {c : Invocation base} {m : Memory}
    (frame : MemoryChange c.cpu.mem m (scope base c.cpu c.n).exclusive) :
    Writable m (localTemporary c.cpu) :=
  ⟨temporary_valid c, rfl, fun p h => (frame.writings p 1).trans (c.stackWritable p (temporary_inside c p h))⟩

structure CopyGrants (s : State) (dst : Word) : Prop where
  aligned : s.spAligned = true
  read : ∀ i : Fin 4, s.mem.canRead (s.sp + 32#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  write : ∀ i : Fin 4, s.mem.canWrite (dst + BitVec.ofNat 64 (8 * i.val)) 8 = true

def valueTarget (s : State) : Word := s.readReg64 .x19 + (s.readReg64 .x22 <<< 5)

def copiedValue (s : State) : State := runDecoded copyValue s

def copiedPower (s : State) : State := runDecoded copyPower s

structure Copied (s t : State) (dst : Word) (size : Nat) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 size
  stack : t.sp = s.sp
  status : t.status = s.status
  memory : t.mem = writeLimbs s.mem dst (readLimbs s.mem (temporary s).base)

private theorem copy_grants_explicit {s : State} {dst : Word} (g : CopyGrants s dst) :
    s.mem.canRead (s.sp + 32#64) 8 = true ∧
    s.mem.canRead (s.sp + 40#64) 8 = true ∧
    s.mem.canRead (s.sp + 48#64) 8 = true ∧
    s.mem.canRead (s.sp + 56#64) 8 = true ∧
    s.mem.canWrite dst 8 = true ∧
    s.mem.canWrite (dst + 8#64) 8 = true ∧
    s.mem.canWrite (dst + 16#64) 8 = true ∧
    s.mem.canWrite (dst + 24#64) 8 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, g.write 1, g.write 2, g.write 3⟩
  · simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] using g.read 0
  · simpa only [BitVec.add_assoc] using g.read 1
  · simpa only [BitVec.add_assoc] using g.read 2
  · simpa only [BitVec.add_assoc] using g.read 3
  · simpa only [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 from rfl, BitVec.add_zero] using g.write 0

set_option maxHeartbeats 2400000 in
theorem value_copy (s : State) (g : CopyGrants s (valueTarget s)) :
    Copied s (copiedValue s) (valueTarget s) 20 := by
  obtain ⟨r0, r1, r2, r3, w0, w1, w2, w3⟩ := copy_grants_explicit g
  have aligned := g.aligned
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  simp (config := {decide := true}) [valueTarget, State.readReg64, State.readReg, Reg.x19, Reg.x22, RegFile.read, BitVec.add_assoc] at w0 w1 w2 w3
  constructor <;>
    simp (config := {decide := true}) [copiedValue, valueTarget, copyValue, runDecoded, execInstWithSvc,
      execAddSubShift, evalAddSub, execLdp, execStp, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, State.spAligned, aligned, r0, r1, r2, r3, w0, w1, w2, w3,
      addWithCarry64_add, shiftVal, shift64, State.readReg64, State.readReg, State.writeReg64,
      State.writeReg, State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
      Memory.readSized, Memory.writeSized, MemWidth.bytes, writeLimbs, readLimbs, writeWords,
      wordAt, temporary, BitVec.add_assoc, Crypto.ARM64.Imported.canWrite_write64]

set_option maxHeartbeats 2400000 in
theorem power_copy (s : State) (g : CopyGrants s s.sp) : Copied s (copiedPower s) s.sp 16 := by
  obtain ⟨r0, r1, r2, r3, w0, w1, w2, w3⟩ := copy_grants_explicit g
  have aligned := g.aligned
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  constructor <;>
    simp (config := {decide := true}) [copiedPower, copyPower, runDecoded, execInstWithSvc,
      execLdp, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.spAligned,
      aligned, r0, r1, r2, r3, w0, w1, w2, w3, State.readReg64, State.readReg, State.writeReg64,
      State.writeReg, State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
      Memory.readSized, Memory.writeSized, MemWidth.bytes, writeLimbs, readLimbs, writeWords,
      wordAt, temporary, BitVec.add_assoc, Crypto.ARM64.Imported.canWrite_write64]

def copyTrace (pc sp dst : Word) (value : Bool) : List InstructionObservation :=
  let head := if value then [⟨pc, pc + 4#64, sp, sp, []⟩] else []
  let p := if value then pc + 4#64 else pc
  head ++ [⟨p, p + 4#64, sp, sp, [⟨false, sp + 32#64, 8⟩, ⟨false, sp + 40#64, 8⟩]⟩,
   ⟨p + 4#64, p + 8#64, sp, sp, [⟨false, sp + 48#64, 8⟩, ⟨false, sp + 56#64, 8⟩]⟩,
   ⟨p + 8#64, p + 12#64, sp, sp, [⟨true, dst, 8⟩, ⟨true, dst + 8#64, 8⟩]⟩,
   ⟨p + 12#64, p + 16#64, sp, sp, [⟨true, dst + 16#64, 8⟩, ⟨true, dst + 24#64, 8⟩]⟩]

set_option maxHeartbeats 2400000 in
theorem value_copy_events (s : State) (g : CopyGrants s (valueTarget s)) :
    decodedEvents copyValue s = copyTrace s.pc s.sp (valueTarget s) true := by
  obtain ⟨r0, r1, r2, r3, w0, w1, w2, w3⟩ := copy_grants_explicit g
  have aligned := g.aligned
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  simp (config := {decide := true}) [valueTarget, State.readReg64, State.readReg, Reg.x19, Reg.x22, RegFile.read, BitVec.add_assoc] at w0 w1 w2 w3
  simp (config := {decide := true}) [copyTrace, copyValue, decodedEvents, instructionObservation, dataAccesses,
      execInstWithSvc, execAddSubShift, evalAddSub, execLdp, execStp, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, State.spAligned, aligned, r0, r1, r2, r3, w0, w1, w2, w3,
      addWithCarry64_add, shiftVal, shift64, valueTarget, State.readReg64, State.readReg, State.writeReg64,
      State.writeReg, State.advancePC, State.setPC, State.setMem, RegFile.read, RegFile.write,
      Memory.readSized, Memory.writeSized, MemWidth.bytes, BitVec.add_assoc, Crypto.ARM64.Imported.canWrite_write64]

set_option maxHeartbeats 2400000 in
theorem power_copy_events (s : State) (g : CopyGrants s s.sp) :
    decodedEvents copyPower s = copyTrace s.pc s.sp s.sp false := by
  obtain ⟨r0, r1, r2, r3, w0, w1, w2, w3⟩ := copy_grants_explicit g
  have aligned := g.aligned
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  simp (config := {decide := true}) [copyTrace, copyPower, decodedEvents, instructionObservation, dataAccesses,
      execInstWithSvc, execLdp, execStp, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, State.spAligned, aligned, r0, r1, r2, r3, w0, w1, w2, w3,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setMem,
      RegFile.read, RegFile.write, Memory.readSized, Memory.writeSized, MemWidth.bytes, BitVec.add_assoc,
      Crypto.ARM64.Imported.canWrite_write64]

theorem grants_from_regions (s : State) (dst : Region) (size : dst.bytes = 32)
    (aligned : s.sp.toNat % 16 = 0) (read : Readable s.mem (temporary s))
    (write : Writable s.mem dst) : CopyGrants s dst.base := by
  refine ⟨?_, ?_, ?_⟩
  · unfold State.spAligned
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    simpa only [BitVec.toNat_and, show (15#64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] using aligned
  · intro i
    exact caller_region_read _ _ read.valid read.allows (8 * i.val) 8
      (by have := i.isLt; change 8 * i.val + 8 ≤ 32; omega)
  · intro i
    exact caller_region_write _ _ write.valid write.allows (8 * i.val) 8
      (by rw [size]; have := i.isLt; omega)

theorem copy_value_registers (s : State) : RegisterFrame loopRegisters s (copiedValue s) :=
  decoded_register_frame _ copyValue s (by decide +kernel)

theorem copy_power_registers (s : State) : RegisterFrame loopRegisters s (copiedPower s) :=
  decoded_register_frame _ copyPower s (by decide +kernel)

end Crypto.Kzg.ShiftVals.ARM64
