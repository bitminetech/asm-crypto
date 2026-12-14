import Proofs.BlsFp12CyclotomicPow.ARMEntry
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 11500

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enter_code enteredState
  save_code_events frameEnterEvents writeWords_canRead)

def captureEvents (pc stack exponentAddress : Word) : List InstructionObservation :=
  frameEnterEvents pc stack 96#64 ++
    [⟨pc + 28#64, pc + 32#64, stack - 96#64, stack - 672#64, []⟩,
     ⟨pc + 32#64, pc + 36#64, stack - 672#64, stack - 672#64, []⟩,
     ⟨pc + 36#64, pc + 40#64, stack - 672#64, stack - 672#64, []⟩,
     ⟨pc + 40#64, pc + 44#64, stack - 672#64, stack - 672#64, [⟨false, exponentAddress, 8⟩]⟩]

private theorem captured_data_events (s : Arm64.State) (r : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    decodedEvents saveArgs s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp - 576#64, []⟩,
     ⟨s.pc + 4#64, s.pc + 8#64, s.sp - 576#64, s.sp - 576#64, []⟩,
     ⟨s.pc + 8#64, s.pc + 12#64, s.sp - 576#64, s.sp - 576#64, []⟩,
     ⟨s.pc + 12#64, s.pc + 16#64, s.sp - 576#64, s.sp - 576#64, [⟨false, s.readReg64 .x1, 8⟩]⟩] := by
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at r
  have sub : (Arm64.AddWithCarry64 s.sp (18446744073709551039#64) true).1 = s.sp - 576#64 :=
    Crypto.ARM64.Imported.addWithCarry64_sub _ 576#64
  simp (config := {decide := true}) [sub, saveArgs, Arm64.execAddSubImm, Arm64.evalAddSub, move, decodedEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.execLdr, Arm64.evalLogical, Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.advancePC, Arm64.Memory.readSized,
    Arm64.shiftVal, Arm64.shift64, BitVec.add_assoc, r]


theorem capture_trace {base : Word} (c : Invocation base) :
    decodedEvents capture c.cpu = captureEvents c.cpu.pc c.cpu.sp (exponentRegion c.cpu).base := by
  let parent := enteredState c.cpu 96#64
  have aligned : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 :=
    save_alignment _ (by simpa [Arm64.State.spAligned] using c.stackAligned)
  have writes (i : Fin 12) : c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    apply writable_bytes
    intro k inside
    apply c.writeStack
    apply save_inside c
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← save_base]
    exact caller_region_contains_offset _ (save_valid c) _ (by change _ < 96; have := i.isLt; omega)
  have read : c.cpu.mem.canRead (exponentRegion c.cpu).base 8 = true := by
    apply readable_bytes
    intro i inside
    exact c.readExponent _ (caller_region_contains_offset _ c.exponentValid _ inside)
  have ready : parent.mem.canRead (parent.readReg64 .x1) 8 = true :=
    writeWords_canRead _ _ _ _ _ _ read
  rw [capture_split, decodedEvents_append, save_code_events _ _ c.stackAligned aligned writes,
    enter_code _ _ c.stackAligned aligned writes, captured_data_events _ ready]
  have parentPc : parent.pc = c.cpu.pc + 28#64 := rfl
  have parentSp : parent.sp = c.cpu.sp - 96#64 := rfl
  have parentExp : parent.readReg64 .x1 = (exponentRegion c.cpu).base := rfl
  change frameEnterEvents c.cpu.pc c.cpu.sp 96#64 ++
    [⟨parent.pc, parent.pc + 4#64, parent.sp, parent.sp - 576#64, []⟩,
     ⟨parent.pc + 4#64, parent.pc + 8#64, parent.sp - 576#64, parent.sp - 576#64, []⟩,
     ⟨parent.pc + 8#64, parent.pc + 12#64, parent.sp - 576#64, parent.sp - 576#64, []⟩,
     ⟨parent.pc + 12#64, parent.pc + 16#64, parent.sp - 576#64, parent.sp - 576#64, [⟨false, parent.readReg64 .x1, 8⟩]⟩] = _
  rw [parentPc, parentSp, parentExp]
  simp only [captureEvents, BitVec.add_assoc, BitVec.sub_sub]
  rfl

theorem capture_public {base : Word} {c d : Invocation base} (same : SamePublic c.cpu d.cpu) :
    decodedEvents capture c.cpu = decodedEvents capture d.cpu := by
  rw [capture_trace c, capture_trace d, same.pc, same.stack, same.exponentAddress]

end Crypto.BlsFp12CyclotomicPow.ARM64
