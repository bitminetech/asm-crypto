import Proofs.Ed25519PublicKey.RISCV64PointCalls
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.Poly1305.RISCV64

def encodeInstructions := Ed25519PublicKeyImage.RISCV64.point_encode

def encodeEntryCode : List Op := callerEnter 96 ++ [scalar (.add 8 0 10) 2, scalar (.add 9 0 11) 2]
def encodePowerCall : List Op := [scalar (.addi 10 9 64#64) 4, scalar (.auipc 11 4096#64) 4,
  scalar (.addi 11 11 (-0x78c#64)) 4, scalar (.add 12 0 2) 2, .core (.core (.jal 1#5 738#64))]
def encodeXCall : List Op := [scalar (.addi 10 2 32#64) 2, scalar (.add 11 0 9) 2, scalar (.add 12 0 2) 2,
  .core (.core (.jal 1#5 1096#64))]
def encodeYCall : List Op := [scalar (.addi 10 2 64#64) 2, scalar (.addi 11 9 32#64) 4, scalar (.add 12 0 2) 2,
  .core (.core (.jal 1#5 1084#64))]
def encodeFreezeXCall : List Op := [scalar (.addi 10 2 32#64) 2, scalar (.addi 11 2 32#64) 2,
  .core (.core (.jal 1#5 884#64))]
def encodeFreezeYCall : List Op := [scalar (.addi 10 2 64#64) 2, scalar (.addi 11 2 64#64) 2,
  .core (.core (.jal 1#5 876#64))]
def encodeOutputWord (i : Nat) : List Op :=
  [scalar (.load .double 5 2 (BitVec.ofNat 64 (64 + 8 * i))) 2,
    scalar (.store .double 5 8 (BitVec.ofNat 64 (8 * i))) 4]
def encodeFinishCode : List Op :=
  [scalar (.load .double 5 2 32#64) 2, scalar (.slli 5 5 63#6) 2, scalar (.load .double 6 2 88#64) 2,
    scalar (.or 6 6 5) 4] ++ (List.range 4).flatMap encodeOutputWord ++
    [scalar (.store .double 6 8 24#64) 4]
def encodeReturnCode := callerLeave 96

def encodeEntryImage := encodeInstructions.take 16
def encodePowerImage := (encodeInstructions.drop 16).take 5
def encodeXImage := (encodeInstructions.drop 21).take 4
def encodeYImage := (encodeInstructions.drop 25).take 4
def encodeFreezeXImage := (encodeInstructions.drop 29).take 3
def encodeFreezeYImage := (encodeInstructions.drop 32).take 3
def encodeFinishImage := (encodeInstructions.drop 35).take 13
def encodeReturnImage := encodeInstructions.drop 48

set_option maxRecDepth 8192 in
theorem encodeFragments_decoded :
    encodeEntryImage.mapM decodeChunk = some encodeEntryCode ∧
    encodePowerImage.mapM decodeChunk = some encodePowerCall ∧
    encodeXImage.mapM decodeChunk = some encodeXCall ∧
    encodeYImage.mapM decodeChunk = some encodeYCall ∧
    encodeFreezeXImage.mapM decodeChunk = some encodeFreezeXCall ∧
    encodeFreezeYImage.mapM decodeChunk = some encodeFreezeYCall ∧
    encodeFinishImage.mapM decodeChunk = some encodeFinishCode ∧
    encodeReturnImage.mapM decodeChunk = some encodeReturnCode := by decide +kernel

end Crypto.Ed25519.PublicKey.RISCV64
