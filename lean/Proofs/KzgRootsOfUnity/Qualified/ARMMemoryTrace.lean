import Proofs.KzgRootsOfUnity.Qualified.ARMPrelude
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private def exponent_load_trace (pc sp address : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, address, 8⟩, ⟨false, address + 8#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp,
     [⟨false, address + 16#64, 8⟩, ⟨false, address + 24#64, 8⟩]⟩]

theorem exponent_load_events (s : State) (address : Word)
    (addressing : s.pc + BitVec.ofNat 64 (arm64ExponentOffset - 0x38) = address)
    (first : s.mem.canRead address 8 = true)
    (second : s.mem.canRead (address + 8#64) 8 = true)
    (third : s.mem.canRead (address + 16#64) 8 = true)
    (fourth : s.mem.canRead (address + 24#64) 8 = true) :
    decodedEvents exponentLoad s = exponent_load_trace s.pc s.sp address := by
  simp (config := {decide := true}) [exponentLoad, exponent_load_trace, decodedEvents,
    instructionObservation, dataAccesses, execInstWithSvc, execLdp, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, addressing, first, second, third, fourth,
    State.readReg64, State.writeReg64, State.writeReg, State.advancePC,
    RegFile.read, RegFile.write, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, BitVec.add_assoc]

private def exponent_store_trace (pc sp : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨true, sp, 8⟩, ⟨true, sp + 8#64, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨true, sp + 16#64, 8⟩, ⟨true, sp + 24#64, 8⟩]⟩]

theorem exponent_store_events (s : State) (aligned : s.spAligned = true)
    (write : ∀ i : Fin 4, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents writeExponent s = exponent_store_trace s.pc s.sp := by
  have w0 : s.mem.canWrite s.sp 8 = true := by simpa using write 0
  have w1 : s.mem.canWrite (s.sp + 8#64) 8 = true := write 1
  have w2 : s.mem.canWrite (s.sp + 16#64) 8 = true := write 2
  have w3 : s.mem.canWrite (s.sp + 24#64) 8 = true := write 3
  have alignedBits : (s.sp &&& 15#64) == 0#64 := aligned
  simp (config := {decide := true}) [writeExponent, exponent_store_trace, decodedEvents,
    instructionObservation, dataAccesses, execInstWithSvc, execStp, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, State.spAligned, alignedBits, w0, w1, w2, w3, State.setMem,
    State.readReg64, State.writeReg64, State.writeReg, State.advancePC,
    Memory.writeSized, BitVec.add_assoc]

theorem exponent_store_position (s : State) (aligned : s.spAligned = true)
    (write : ∀ i : Fin 4, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    (runDecoded writeExponent s).pc = s.pc + 8#64 ∧ (runDecoded writeExponent s).sp = s.sp := by
  have pc := congrArg State.pc (exponent_write s aligned write)
  have sp := congrArg State.sp (exponent_write s aligned write)
  exact ⟨pc, sp⟩

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
