import Proofs.BlsG1Uncompress.ARMEntry
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64
open Crypto.ARM64.Imported (DataAccess InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private def foldRegister (r : Reg) : Instr := .logicalShift .W64 .ORR .x9 .x9 r .LSL 0

private def scanCode : List Instr :=
  [.ldr .W32 .B8 false .x9 (.Offset .x19 1),
   .ldr .W64 .X64 false .x10 (.Offset .x19 8), foldRegister .x10,
   .ldp .W64 false .x10 .x11 (.Offset .x19 16), foldRegister .x10, foldRegister .x11,
   .ldr .W64 .X64 false .x10 (.Offset .x19 32), foldRegister .x10,
   .ldr .W64 .X64 false .x10 (.Offset .x19 40), foldRegister .x10,
   .ldr .W32 .H16 false .x10 (.UnscaledOffset .x19 2), foldRegister .x10,
   .ldr .W32 .W32 false .x10 (.UnscaledOffset .x19 4), foldRegister .x10]

theorem infinity_scan_shape : scanInfinityTail = scanCode := by decide +kernel

def tailValue (m : Memory) (p : BitVec 64) : BitVec 64 :=
  (m.read8 (p + 1)).zeroExtend 64 ||| m.read64 (p + 8) ||| m.read64 (p + 16) |||
    m.read64 (p + 24) ||| m.read64 (p + 32) ||| m.read64 (p + 40) |||
    (m.read16 (p + 2)).zeroExtend 64 ||| (m.read32 (p + 4)).zeroExtend 64

structure ScanReads (m : Memory) (p : BitVec 64) : Prop where
  at1 : m.canRead (p + 1) 1 = true
  at2 : m.canRead (p + 2) 2 = true
  at4 : m.canRead (p + 4) 4 = true
  at8 : m.canRead (p + 8) 8 = true
  at16 : m.canRead (p + 16) 8 = true
  at24 : m.canRead (p + 24) 8 = true
  at32 : m.canRead (p + 32) 8 = true
  at40 : m.canRead (p + 40) 8 = true

structure Scanned (s out : State) : Prop where
  value : out.readReg64 .x9 = tailValue s.mem (s.readReg64 .x19)
  input : out.readReg64 .x19 = s.readReg64 .x19
  output : out.readReg64 .x20 = s.readReg64 .x20
  sp : out.sp = s.sp
  pc : out.pc = s.pc + 56#64
  memory : out.mem = s.mem
  live : out.status = s.status

set_option maxRecDepth 17000 in
set_option maxHeartbeats 5500000 in
theorem scan_effect (s : State) (access : ScanReads s.mem (s.readReg64 .x19)) :
    Scanned s (runDecoded scanInfinityTail s) := by
  rcases access with ⟨a1, a2, a4, a8, a16, a24, a32, a40⟩
  simp (config := {decide := true}) [State.readReg64, RegFile.read]
    at a1 a2 a4 a8 a16 a24 a32 a40
  rw [infinity_scan_shape]
  constructor <;>
    simp (config := {decide := true}) [scanCode, foldRegister, runDecoded, execInstWithSvc,
      execLdr, execLdp, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Memory.readSized, MemWidth.bytes,
      execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
      tailValue, BitVec.add_assoc, BitVec.zeroExtend, Reg.x9, Reg.x10, Reg.x11, Reg.x19,
      a1, a2, a4, a8, a16, a24, a32, a40]

private def rejectNonzero : Instr := .cbz .W64 true .x9 0x1c0

theorem test_scan_shape : testInfinityTail = [rejectNonzero] := by decide +kernel

def scanEvents (pc sp input : BitVec 64) : List InstructionObservation :=
  let read (offset : BitVec 64) (width : Nat) : DataAccess := ⟨false, input + offset, width⟩
  let observe (offset : BitVec 64) (access : List DataAccess) : InstructionObservation :=
    ⟨pc + offset, pc + (offset + 4#64), sp, sp, access⟩
  [observe 0 [read 1 1], observe 4 [read 8 8], observe 8 [],
   observe 12 [read 16 8, read 24 8], observe 16 [], observe 20 [],
   observe 24 [read 32 8], observe 28 [], observe 32 [read 40 8], observe 36 [],
   observe 40 [read 2 2], observe 44 [], observe 48 [read 4 4], observe 52 []]

theorem scan_events_length (pc sp source : BitVec 64) : (scanEvents pc sp source).length = 14 := rfl

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem scan_observations (s : State) (access : ScanReads s.mem (s.readReg64 .x19)) :
    decodedEvents scanInfinityTail s = scanEvents s.pc s.sp (s.readReg64 .x19) := by
  rcases access with ⟨a1, a2, a4, a8, a16, a24, a32, a40⟩
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at a1 a2 a4 a8 a16 a24 a32 a40
  rw [infinity_scan_shape]
  simp (config := {decide := true}) [scanCode, foldRegister, scanEvents, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execLdr, execLdp, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, Memory.readSized, MemWidth.bytes, execLogicalShift, evalLogical, shiftVal,
    shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc, Reg.x9, Reg.x10, Reg.x11, Reg.x19,
    a1, a2, a4, a8, a16, a24, a32, a40]

end Crypto.BlsG1Uncompress.ARM64
