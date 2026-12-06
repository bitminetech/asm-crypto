import Models.Ed25519PublicKeyImage
import Proofs.Poly1305.ARM64Replay
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Poly1305.ARM64 (callerEnter callerLeave routineImage checkStraightLine decodeAt)

def expandImage (windows : Bool) :=
  if windows then Ed25519PublicKeyImage.ARM64.expand.set 23 Ed25519PublicKeyImage.ARM64.expand_windowsSha512Call
  else Ed25519PublicKeyImage.ARM64.expand

def expandProgram (windows : Bool) := routineImage (expandImage windows)

def expandHashOffset (windows : Bool) : BitVec 64 := if windows then 24288#64 else (-3088#64)
def expandCall (windows : Bool) : Arm64.Instr := .bl (expandHashOffset windows - 92#64)
def expandSave := callerEnter 64#12
def expandRestore := callerLeave 64#12

def expandDescriptorHeader : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
    .moveWide .W64 .MOVZ .x9 56#16 0, .moveWide .W64 .MOVZ .x10 24#16 0,
    .stp .W64 .x9 .x10 (.Offset .sp 0),
    .moveWide .W64 .MOVZ .x9 32#16 0, .str .W64 .x9 (.Offset .sp 16#64)]

def expandDescriptorPayload : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x15 .sp 0#12 false,
    .addSubImm .W64 .ADD .x13 .x1 0#12 false, .addSubImm .W64 .ADD .x14 .x15 24#12 false,
    .ldp .W64 false .x9 .x10 (.Offset .x13 0), .ldp .W64 false .x11 .x12 (.Offset .x13 16#64),
    .stp .W64 .x9 .x10 (.Offset .x14 0), .stp .W64 .x11 .x12 (.Offset .x14 16#64)]

def expandHashArgs : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 0#12 false, .logicalShift .W64 .ORR .x1 .xzr .x19 .LSL 0]

def expandClamp : List Arm64.Instr :=
  [.ldr .W32 .B8 false .x9 (.Offset .x19 0), .logicalImm .W32 .AND .x9 .x9 0x000000f8000000f8#64, .str .B8 .x9 (.Offset .x19 0),
    .ldr .W32 .B8 false .x9 (.Offset .x19 31#64), .logicalImm .W32 .AND .x9 .x9 0x0000007f0000007f#64,
    .logicalImm .W32 .ORR .x9 .x9 0x0000004000000040#64, .str .B8 .x9 (.Offset .x19 31#64)]


set_option maxRecDepth 8192 in
theorem expand_decodes (windows : Bool) :
    checkStraightLine (expandProgram windows) 0 expandSave = true ∧
    checkStraightLine (expandProgram windows) 32 expandDescriptorHeader = true ∧
    checkStraightLine (expandProgram windows) 56 expandDescriptorPayload = true ∧
    checkStraightLine (expandProgram windows) 84 expandHashArgs = true ∧
    decodeAt (expandProgram windows) 92 = some (expandCall windows) ∧
    checkStraightLine (expandProgram windows) 96 expandClamp = true ∧
    checkStraightLine (expandProgram windows) 124 expandRestore = true := by cases windows <;> decide +kernel

end Crypto.Ed25519.PublicKey.ARM64
