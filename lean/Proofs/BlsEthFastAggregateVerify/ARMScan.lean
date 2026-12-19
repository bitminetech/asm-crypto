import Proofs.BlsEthFastAggregateVerify.Infinity
import Proofs.BlsEthFastAggregateVerify.ARMClose

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

namespace Crypto.BlsEthFastAggregateVerify.ARM64.Empty

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add DataAccess InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.BlsG2Uncompress.ARM64 (tailValue)
open Crypto.BlsEthFastAggregateVerify.Image
private def foldRegister (r : Reg) : Instr := .logicalShift .W64 .ORR .x9 .x9 r .LSL 0

def scanCode : List Instr :=
  [.ldr .W32 .B8 false .x9 (.Offset .x2 0),
   .logicalImm .W64 .EOR .x9 .x9 192#64,
   .ldr .W32 .B8 false .x10 (.Offset .x2 1), foldRegister .x10,
   .ldr .W32 .H16 false .x10 (.UnscaledOffset .x2 2), foldRegister .x10,
   .ldr .W32 .W32 false .x10 (.UnscaledOffset .x2 4), foldRegister .x10,
   .addSubImm .W64 .ADD .x11 .x2 8#12 false] ++
    (List.replicate 11 [.ldr .W64 .X64 false .x10 (.PostIndex .x11 8), foldRegister .x10]).flatten

theorem infinity_scan_shape :
    Crypto.Poly1305.ARM64.checkStraightLine (Crypto.Poly1305.ARM64.routineImage arm64Instructions)
      100 scanCode = true := by decide +kernel

structure ScanReads (m : Memory) (p : BitVec 64) : Prop where
  at0 : m.canRead p 1 = true
  at1 : m.canRead (p + 1) 1 = true
  at2 : m.canRead (p + 2) 2 = true
  at4 : m.canRead (p + 4) 4 = true
  at8 : m.canRead (p + 8) 8 = true
  at16 : m.canRead (p + 16) 8 = true
  at24 : m.canRead (p + 24) 8 = true
  at32 : m.canRead (p + 32) 8 = true
  at40 : m.canRead (p + 40) 8 = true
  at48 : m.canRead (p + 48) 8 = true
  at56 : m.canRead (p + 56) 8 = true
  at64 : m.canRead (p + 64) 8 = true
  at72 : m.canRead (p + 72) 8 = true
  at80 : m.canRead (p + 80) 8 = true
  at88 : m.canRead (p + 88) 8 = true

structure Scanned (s out : State) : Prop where
  value : out.readReg64 .x9 = headDiff s.mem (s.readReg64 .x2) ||| tailValue s.mem (s.readReg64 .x2)
  input : out.readReg64 .x2 = s.readReg64 .x2
  output : out.readReg64 .x4 = s.readReg64 .x4
  sp : out.sp = s.sp
  pc : out.pc = s.pc + 124#64
  platform : out.readReg64 .x18 = s.readReg64 .x18
  vectors : out.vregs = s.vregs
  fpsr : out.fpsr = s.fpsr
  thread : out.tpidrEl0 = s.tpidrEl0
  memory : out.mem = s.mem
  live : out.status = s.status

set_option maxRecDepth 32000 in
set_option maxHeartbeats 14000000 in
theorem scan_effect (s : State) (access : ScanReads s.mem (s.readReg64 .x2)) :
    Scanned s (runDecoded scanCode s) := by
  rcases access with ⟨a0, a1, a2, a4, a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, a88⟩
  simp (config := {decide := true}) [State.readReg64, RegFile.read]
    at a0 a1 a2 a4 a8 a16 a24 a32 a40 a48 a56 a64 a72 a80 a88
  constructor <;>
    simp (config := {decide := true}) [scanCode, foldRegister, runDecoded, execInstWithSvc,
      execLdr, execAddSubImm, evalAddSub, addWithCarry64_add, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, Memory.readSized, MemWidth.bytes,
      execLogicalImm, execLogicalShift, evalLogical, shiftVal, shift64, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
      tailValue, headDiff, BitVec.or_assoc, BitVec.add_assoc, BitVec.zeroExtend, Reg.x9, Reg.x10, Reg.x11, Reg.x2,
      a0, a1, a2, a4, a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, a88]

def scanEvents (pc sp input : BitVec 64) : List InstructionObservation :=
  let read (offset : BitVec 64) (width : Nat) : DataAccess := ⟨false, input + offset, width⟩
  let observe (offset : BitVec 64) (access : List DataAccess) : InstructionObservation :=
    ⟨pc + offset, pc + (offset + 4#64), sp, sp, access⟩
  [observe 0 [read 0 1], observe 4 [], observe 8 [read 1 1], observe 12 [], observe 16 [read 2 2], observe 20 [],
   observe 24 [read 4 4], observe 28 [], observe 32 [],
   observe 36 [read 8 8], observe 40 [],
   observe 44 [read 16 8], observe 48 [],
   observe 52 [read 24 8], observe 56 [],
   observe 60 [read 32 8], observe 64 [],
   observe 68 [read 40 8], observe 72 [],
   observe 76 [read 48 8], observe 80 [],
   observe 84 [read 56 8], observe 88 [],
   observe 92 [read 64 8], observe 96 [],
   observe 100 [read 72 8], observe 104 [],
   observe 108 [read 80 8], observe 112 [],
   observe 116 [read 88 8], observe 120 []]

theorem scan_events_length (pc sp source : BitVec 64) : (scanEvents pc sp source).length = 31 := rfl

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem scan_observations (s : State) (access : ScanReads s.mem (s.readReg64 .x2)) :
    decodedEvents scanCode s = scanEvents s.pc s.sp (s.readReg64 .x2) := by
  rcases access with ⟨a0, a1, a2, a4, a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, a88⟩
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at a0 a1 a2 a4 a8 a16 a24 a32 a40 a48 a56 a64 a72 a80 a88
  simp (config := {decide := true}) [scanCode, foldRegister, scanEvents, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execLdr, execAddSubImm, evalAddSub, addWithCarry64_add, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, Memory.readSized, MemWidth.bytes, execLogicalImm, execLogicalShift, evalLogical, shiftVal,
    shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc, Reg.x9, Reg.x10, Reg.x11, Reg.x2,
    a0, a1, a2, a4, a8, a16, a24, a32, a40, a48, a56, a64, a72, a80, a88]

#print axioms infinity_scan_shape
#print axioms scan_effect
#print axioms scan_events_length
#print axioms scan_observations

end Crypto.BlsEthFastAggregateVerify.ARM64.Empty
