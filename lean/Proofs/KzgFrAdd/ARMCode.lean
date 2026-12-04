import Models.KzgFrAddImage
import Proofs.KzgFrSub.ARMEffects

namespace Crypto.Kzg.FrAdd.ARM64

open Crypto.Kzg.FrSub.ARM64 (armInputs armModulus armFinish)

def addCode : List Arm64.Instr :=
  [.addSubShift .W64 .ADDS .x3 .x3 .x7 .LSL 0,
   .addSubCarry .W64 .ADDS .x4 .x4 .x8,
   .addSubCarry .W64 .ADDS .x5 .x5 .x9,
   .addSubCarry .W64 .ADDS .x6 .x6 .x10,
   .addSubCarry .W64 .ADD .x11 .xzr .xzr]

def locateModulus : List Arm64.Instr :=
  [.adr false .x12 (BitVec.ofNat 64 (arm64ModulusOffset - 36))]

def subtractCode : List Arm64.Instr :=
  [.addSubShift .W64 .SUBS .x7 .x3 .x7 .LSL 0,
   .addSubCarry .W64 .SUBS .x8 .x4 .x8,
   .addSubCarry .W64 .SUBS .x9 .x5 .x9,
   .addSubCarry .W64 .SUBS .x10 .x6 .x10,
   .addSubCarry .W64 .SUBS .xzr .x11 .xzr]

def selectCode : List Arm64.Instr :=
  [.condSelect .W64 .CSEL .x3 .x7 .x3 .CS,
   .condSelect .W64 .CSEL .x4 .x8 .x4 .CS,
   .condSelect .W64 .CSEL .x5 .x9 .x5 .CS,
   .condSelect .W64 .CSEL .x6 .x10 .x6 .CS]

def code : List Arm64.Instr :=
  armInputs ++ addCode ++ locateModulus ++ armModulus ++ subtractCode ++ selectCode ++ armFinish

set_option maxRecDepth 8192 in
theorem decoded_exact : arm64Instructions.mapM Crypto.Keccak256.ARM64.decodeChunk = some code := by
  decide +kernel

end Crypto.Kzg.FrAdd.ARM64
