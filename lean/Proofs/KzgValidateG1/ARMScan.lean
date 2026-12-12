import Proofs.KzgValidateG1.ARMImage
import Proofs.KzgValidateG1.Reference
import Proofs.BlsG1Uncompress.ARMInfinityBytes

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

namespace Crypto.KzgValidateG1.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded DataAccess InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsG1Uncompress.ARM64 (ScanReads readMemoryBytes tailValue tail_value_eq)
open Crypto.Poly1305.ARM64 (addImm)

def scanValue (s : State) : BitVec 64 :=
  let p := s.readReg64 .x19
  let m := s.mem
  (((m.read8 p).zeroExtend 64 ^^^ 0xc0#64) ||| (m.read8 (p + 1)).zeroExtend 64) |||
    (m.read16 (p + 2)).zeroExtend 64 ||| (m.read32 (p + 4)).zeroExtend 64 |||
    m.read64 (p + 8) ||| m.read64 (p + 16) ||| m.read64 (p + 24) |||
    m.read64 (p + 32) ||| m.read64 (p + 40)

structure Scanned (s t : State) : Prop where
  value : t.readReg64 .x9 = scanValue s
  input : t.readReg64 .x19 = s.readReg64 .x19
  output : t.readReg64 .x20 = s.readReg64 .x20
  sp : t.sp = s.sp
  pc : t.pc = s.pc + 76#64
  memory : t.mem = s.mem
  live : t.status = s.status

theorem scan_effect (s : State) (head : s.mem.canRead (s.readReg64 .x19) 1 = true)
    (tail : ScanReads s.mem (s.readReg64 .x19)) :
    Scanned s (runDecoded scan s) := by
  rcases tail with ⟨a1, a2, a4, a8, a16, a24, a32, a40⟩
  simp (config := {decide := true}) [State.readReg64, RegFile.read]
    at head a1 a2 a4 a8 a16 a24 a32 a40
  constructor <;>
    simp (config := {decide := true}) [scan, foldWord, addImm, runDecoded, execInstWithSvc,
      execLdr, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      Memory.readSized, MemWidth.bytes, execAddSubImm, evalAddSub,
      Crypto.ARM64.Imported.addWithCarry64_add, execLogicalImm, execLogicalShift, evalLogical,
      shiftVal, shift64, scanValue, State.readReg, State.writeReg, State.readReg64,
      State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
      BitVec.add_assoc, BitVec.zeroExtend, Reg.x9, Reg.x10, Reg.x11, Reg.x19,
      head, a1, a2, a4, a8, a16, a24, a32, a40]

def scanEvents (pc sp input : BitVec 64) : List InstructionObservation :=
  let read (offset : BitVec 64) (width : Nat) : DataAccess := ⟨false, input + offset, width⟩
  let observe (offset : BitVec 64) (access : List DataAccess) : InstructionObservation :=
    ⟨pc + offset, pc + (offset + 4#64), sp, sp, access⟩
  [observe 0 [read 0 1], observe 4 [], observe 8 [read 1 1], observe 12 [],
   observe 16 [read 2 2], observe 20 [], observe 24 [read 4 4], observe 28 [], observe 32 [],
   observe 36 [read 8 8], observe 40 [], observe 44 [read 16 8], observe 48 [],
   observe 52 [read 24 8], observe 56 [], observe 60 [read 32 8], observe 64 [],
   observe 68 [read 40 8], observe 72 []]

theorem scan_observations (s : State) (head : s.mem.canRead (s.readReg64 .x19) 1 = true)
    (tail : ScanReads s.mem (s.readReg64 .x19)) :
    decodedEvents scan s = scanEvents s.pc s.sp (s.readReg64 .x19) := by
  rcases tail with ⟨a1, a2, a4, a8, a16, a24, a32, a40⟩
  simp (config := {decide := true}) [State.readReg64, RegFile.read]
    at head a1 a2 a4 a8 a16 a24 a32 a40
  simp (config := {decide := true}) [scan, foldWord, addImm, runDecoded, scanEvents, decodedEvents, instructionObservation, dataAccesses, execInstWithSvc,
      execLdr, evalAddrMode, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
      Memory.readSized, MemWidth.bytes, execAddSubImm, evalAddSub,
      Crypto.ARM64.Imported.addWithCarry64_add, execLogicalImm, execLogicalShift, evalLogical,
      shiftVal, shift64, scanValue, State.readReg, State.writeReg, State.readReg64,
      State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
      BitVec.add_assoc, BitVec.zeroExtend, Reg.x9, Reg.x10, Reg.x11, Reg.x19,
      head, a1, a2, a4, a8, a16, a24, a32, a40]

theorem scan_value_zero (s : State) :
    scanValue s = 0 ↔ isInfinity (readMemoryBytes s.mem (s.readReg64 .x19)) := by
  let p := s.readReg64 .x19
  have shape : scanValue s =
      ((s.mem.read8 p).zeroExtend 64 ^^^ 0xc0#64) ||| tailValue s.mem p := by
    unfold scanValue tailValue
    dsimp only
    ac_rfl
  change scanValue s = 0#64 ↔ isInfinity (readMemoryBytes s.mem p)
  rw [shape, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]
  change (_ = _ ∧ tailValue s.mem p = 0) ↔ _
  rw [tail_value_eq]
  unfold isInfinity
  apply and_congr_left'
  have delta : (readMemoryBytes s.mem p)[0] = UInt8.ofBitVec (s.mem.read8 p) := by
    simp [readMemoryBytes]
  rw [delta, ← UInt8.toBitVec_inj]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have h' := congrArg BitVec.toNat h
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)] at h'
    exact h'
  · intro h
    simpa using congrArg (BitVec.zeroExtend 64) h

end Crypto.KzgValidateG1.ARM64
