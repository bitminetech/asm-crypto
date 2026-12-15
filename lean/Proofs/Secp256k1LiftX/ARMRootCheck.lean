import Proofs.Secp256k1LiftX.ARMPaths
import Proofs.P256PointLoad.ARMFinish

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Arm64 (Instr State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)


open Crypto.P256.PointLoad.ARM64 (differenceMask mask_zero)

def compareOutput : List Instr :=
  [.addSubImm .W64 .ADD .x15 .sp 96 false,
   .ldp .W64 false .x9 .x10 (.Offset .x15 0), .ldp .W64 false .x11 .x12 (.Offset .x15 16),
   .addSubImm .W64 .ADD .x15 .sp 32 false,
   .ldp .W64 false .x13 .x14 (.Offset .x15 0), .ldp .W64 false .x15 .x16 (.Offset .x15 16),
   .logicalShift .W64 .EOR .x9 .x9 .x13 .LSL 0, .logicalShift .W64 .EOR .x10 .x10 .x14 .LSL 0,
   .logicalShift .W64 .EOR .x11 .x11 .x15 .LSL 0, .logicalShift .W64 .EOR .x12 .x12 .x16 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0, .logicalShift .W64 .ORR .x11 .x11 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x11 .LSL 0, .moveWide .W64 .MOVZ .x0 5 0]

def compareResult : Instr := .cbz .W64 true .x9 136

def successStatus : Instr := .moveWide .W64 .MOVZ .x0 0 0

theorem comparison_image : checkStraightLine wrapperImage 252 (compareOutput ++ [compareResult]) = true ∧
    checkStraightLine wrapperImage 440 [successStatus] = true := by decide +kernel

structure FinishScan (s t : State) : Prop where
  difference : t.readReg64 .x9 = differenceMask (readLimbs s.mem (s.sp + 96#64)) (readLimbs s.mem (s.sp + 32#64))
  code : t.readReg64 .x0 = 5#64
  pc : t.pc = s.pc + 56#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  tag : t.readReg64 .x21 = s.readReg64 .x21
  running : t.status = s.status

theorem compare_output_effect (s : State) (squared : ReadBlock s.mem (s.sp + 96#64))
    (curve : ReadBlock s.mem (s.sp + 32#64)) : FinishScan s (runDecoded compareOutput s) := by
  obtain ⟨a, b, c, d⟩ := squared
  obtain ⟨e, f, g, h⟩ := curve
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b c d e f g h
  constructor <;> simp (config := {decide := true}) [compareOutput, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.execLdp, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x16, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x28, Arm64.Reg.x21,
    differenceMask, readLimbs,
    BitVec.add_assoc, a, b, c, d, e, f, g, h]

theorem compare_result_effect (s : State) : runDecoded [compareResult] s =
    s.setPC (s.pc + if s.readReg64 .x9 = 0#64 then 4#64 else 136#64) := by
  by_cases same : s.readReg64 .x9 = 0#64 <;>
    simp [compareResult, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg, Arm64.State.advancePC,
      Arm64.State.setPC, same]

end Crypto.Secp256k1.LiftX.ARM64
