import Proofs.BlsFp12Frobenius.ARMEntry

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.ChaCha20.ARM64 (execute)

structure IndexReads (base : Word) (s : Arm64.State) (i : Fin 6) : Prop where
  offsetRead : s.mem.canRead (positionAddr base i) 2 = true
  degreeRead : s.mem.canRead (positionAddr base i + 2#64) 2 = true
  offset : s.mem.read16 (positionAddr base i) = BitVec.ofNat 16 (96 * i.val)
  degree : s.mem.read16 (positionAddr base i + 2#64) = BitVec.ofNat 16 (Crypto.BlsFp12Frobenius.degree i).val

structure Addressed (base : Word) (initial before curr : Arm64.State) (i : Fin 6) : Prop where
  pointers : Pointers base initial curr i.val
  inputLane : curr.readReg64 .x10 = laneAddr (input initial) i
  temporary : curr.readReg64 .x11 = curr.sp
  laneOffset : curr.readReg64 .x23 = BitVec.ofNat 64 (96 * i.val)
  powerIndex : curr.readReg64 .x24 = BitVec.ofNat 64 (degree i).val
  pc : curr.pc = base + 72#64
  memory : curr.mem = before.mem
  live : curr.status = before.status

private theorem index_shift (i : Fin 6) :
    BitVec.ofNat 64 i.val <<< 2 = BitVec.ofNat 64 (4 * i.val) := by
  fin_cases i <;> decide +kernel

private theorem positions_pc (base : Word) :
    base + 48#64 + BitVec.ofInt 64 (arm64PositionsDelta - 48) = (positions base).base := by
  unfold positions
  rw [BitVec.add_assoc]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem addresses_effect {base : Word} {initial s : Arm64.State} {i : Fin 6}
    (state : Pointers base initial s i.val) (pc : s.pc = base + 48#64) (reads : IndexReads base s i)
    (aligned : s.spAligned = true) : Addressed base initial s (runDecoded addresses s) i := by
  have location : s.pc + BitVec.ofInt 64 (arm64PositionsDelta - 48) +
      (s.readReg64 .x22 <<< 2) = positionAddr base i := by
    rw [pc, positions_pc, state.counter, index_shift]
    rfl
  have offExtend16 : (BitVec.ofNat 16 (96 * i.val)).setWidth 64 =
      BitVec.ofNat 64 (96 * i.val) := by fin_cases i <;> decide +kernel
  have indexExtend16 : (BitVec.ofNat 16 (degree i).val).setWidth 64 =
      BitVec.ofNat 64 (degree i).val := by fin_cases i <;> decide +kernel
  have offExtend : (BitVec.ofNat 32 (96 * i.val)).setWidth 64 =
      BitVec.ofNat 64 (96 * i.val) := by fin_cases i <;> decide +kernel
  have indexExtend : (BitVec.ofNat 32 (degree i).val).setWidth 64 =
      BitVec.ofNat 64 (degree i).val := by fin_cases i <;> decide +kernel
  have rawLocation := location
  rw [pc] at rawLocation
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read, Arm64.Reg.x22, BitVec.add_assoc] at rawLocation
  have rawDegree := congrArg (fun address : Word => address + 2#64) rawLocation
  simp only [BitVec.add_assoc] at rawDegree
  have result := state.result
  have operand := state.operand
  have gamma := state.gamma
  have counter := state.counter
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.RegFile.read] at result operand gamma counter
  rw [counter] at rawLocation rawDegree
  obtain ⟨goodOffset, goodDegree, valueOffset, valueDegree⟩ := reads
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [addresses, runDecoded, addImm, execute,
      Arm64.execInstWithSvc, Arm64.execAddSubShift, Arm64.execAddSubImm,
      Arm64.execLdr, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, aligned,
      Arm64.Memory.readSized, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add, Arm64.MemWidth.bytes,
      result, operand, gamma, counter, state.stack, laneAddr,
      location, rawLocation, rawDegree, goodOffset, goodDegree, valueOffset, valueDegree, offExtend, indexExtend, offExtend16, indexExtend16,
      pc, BitVec.add_assoc]

end Crypto.BlsFp12Frobenius.ARM64
