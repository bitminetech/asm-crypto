import Models.Ed25519PublicKeyImage
import Proofs.Poly1305.ARM64Replay
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Poly1305.ARM64 (callerEnter callerLeave routineImage checkStraightLine decodeAt)

def publicKeyProgram := routineImage Ed25519PublicKeyImage.ARM64.public_key

def publicKeySave := callerEnter 192#12
def publicKeyRestore := callerLeave 192#12
def publicKeyExpandArgs : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0, .logicalShift .W64 .ORR .x1 .xzr .x0 .LSL 0,
    .addSubImm .W64 .ADD .x0 .sp 0#12 false]
def publicKeyMultiplyArgs : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x0 .sp 64#12 false, .addSubImm .W64 .ADD .x1 .sp 0#12 false,
    .adr false .x2 0x17a8#64]
def publicKeyEncodeArgs : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0, .addSubImm .W64 .ADD .x1 .sp 64#12 false]
def publicKeyStatusCode : List Arm64.Instr := [.moveWide .W64 .MOVZ .x0 0#16 0]

theorem publicKey_decodes :
    checkStraightLine publicKeyProgram 0 publicKeySave = true ∧
    checkStraightLine publicKeyProgram 32 publicKeyExpandArgs = true ∧
    decodeAt publicKeyProgram 44 = some (.bl (832#64 - 44#64)) ∧
    checkStraightLine publicKeyProgram 48 publicKeyMultiplyArgs = true ∧
    decodeAt publicKeyProgram 60 = some (.bl (2352#64 - 60#64)) ∧
    checkStraightLine publicKeyProgram 64 publicKeyEncodeArgs = true ∧
    decodeAt publicKeyProgram 72 = some (.bl (3760#64 - 72#64)) ∧
    checkStraightLine publicKeyProgram 76 publicKeyStatusCode = true ∧
    checkStraightLine publicKeyProgram 80 publicKeyRestore = true := by decide +kernel

end Crypto.Ed25519.PublicKey.ARM64
