import Proofs.BlsG1Add.ARMSelectorFlags
import Proofs.BlsG1Double.ARMSelectTrace

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsG1Double.ARM64 (observation pairAccesses)

def equalityEvents (pc sp left right : Word) : List InstructionObservation :=
  [observation pc sp [],
   observation (pc+4#64) sp [],
   observation (pc+8#64) sp [],
   observation (pc+12#64) sp (pairAccesses false left),
   observation (pc+16#64) sp (pairAccesses false right),
   observation (pc+20#64) sp [],
   observation (pc+24#64) sp [],
   observation (pc+28#64) sp [],
   observation (pc+32#64) sp [],
   observation (pc+36#64) sp (pairAccesses false (left+16#64)),
   observation (pc+40#64) sp (pairAccesses false (right+16#64)),
   observation (pc+44#64) sp [],
   observation (pc+48#64) sp [],
   observation (pc+52#64) sp [],
   observation (pc+56#64) sp [],
   observation (pc+60#64) sp (pairAccesses false (left+32#64)),
   observation (pc+64#64) sp (pairAccesses false (right+32#64)),
   observation (pc+68#64) sp [],
   observation (pc+72#64) sp [],
   observation (pc+76#64) sp [],
   observation (pc+80#64) sp [],
   observation (pc+84#64) sp [],
   observation (pc+88#64) sp []]

def infinityEvents (pc sp input : Word) : List InstructionObservation :=
  [observation pc sp [],
   observation (pc+4#64) sp [],
   observation (pc+8#64) sp (pairAccesses false input),
   observation (pc+12#64) sp [],
   observation (pc+16#64) sp [],
   observation (pc+20#64) sp (pairAccesses false (input+16#64)),
   observation (pc+24#64) sp [],
   observation (pc+28#64) sp [],
   observation (pc+32#64) sp (pairAccesses false (input+32#64)),
   observation (pc+36#64) sp [],
   observation (pc+40#64) sp [],
   observation (pc+44#64) sp [],
   observation (pc+48#64) sp []]

theorem equality_scan_trace (s : State) (left right : BitVec 12) (dst : BitVec 5) (fixed : dst ≠ 31#5)
    (a : Reads s.mem (s.readReg64 .x3 + left.zeroExtend 64))
    (b : Reads s.mem (s.readReg64 .x3 + right.zeroExtend 64)) :
    decodedEvents (equalityCheck left right (.gpr dst)) s =
      equalityEvents s.pc s.sp (s.readReg64 .x3+left.zeroExtend 64) (s.readReg64 .x3+right.zeroExtend 64) := by
  have a₀ := a 0
  have a₁ := a 1
  have a₂ := a 2
  have a₃ := a 3
  have a₄ := a 4
  have a₅ := a 5
  have b₀ := b 0
  have b₁ := b 1
  have b₂ := b 2
  have b₃ := b 3
  have b₄ := b 4
  have b₅ := b 5
  simp (config := {decide := true}) [State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at a₀ a₁ a₂ a₃ a₄ a₅ b₀ b₁ b₂ b₃ b₄ b₅
  simp (config := {decide := true}) [equalityEvents, observation, pairAccesses, decodedEvents, instructionObservation,
    dataAccesses, Arm64.MemWidth.bytes, equalityCheck, isZero, compare, equalityScan, equalityPair, loadPair, addImm, logic,
    runDecoded, xorWords,  Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.execCondSelect, State.setPState, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
    State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, BitVec.add_assoc, BitVec.or_assoc, addWithCarry64_add,
    a₀, a₁, a₂, a₃, a₄, a₅, b₀, b₁, b₂, b₃, b₄, b₅]

theorem infinity_scan_trace (s : State) (second : Bool) (dst : BitVec 5) (fixed : dst ≠ 31#5)
    (read : Reads s.mem (s.readReg64 (sourceRegister second) + 96#64)) :
    decodedEvents (infinityCheck (sourceRegister second) (.gpr dst)) s =
      infinityEvents s.pc s.sp (s.readReg64 (sourceRegister second)+96#64) := by
  have r₀ := read 0
  have r₁ := read 1
  have r₂ := read 2
  have r₃ := read 3
  have r₄ := read 4
  have r₅ := read 5
  cases second <;>
    simp (config := {decide := true}) [sourceRegister, State.readReg64, Arm64.RegFile.read, BitVec.add_assoc]
      at r₀ r₁ r₂ r₃ r₄ r₅ <;>
    simp (config := {decide := true}) [infinityEvents, observation, pairAccesses, decodedEvents, instructionObservation,
      dataAccesses, Arm64.MemWidth.bytes, infinityCheck, isZero, compare, infinityScan, sourceRegister, BlsG1Double.ARM64.testPair,
      addImm, runDecoded,  Arm64.execInstWithSvc, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.execCondSelect, State.setPState, Arm64.execMoveWide, Arm64.execLdp, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, State.readReg, State.readReg64, State.writeReg,
      State.writeReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, BitVec.add_assoc, BitVec.or_assoc, addWithCarry64_add,
      r₀, r₁, r₂, r₃, r₄, r₅]

end Crypto.BlsG1Add.ARM64
