import Proofs.Ed25519PublicKey.RISCV64PointCalls
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.Poly1305.RISCV64

def publicKeyInstructions := Ed25519PublicKeyImage.RISCV64.public_key

def publicKeySaveCode := callerEnter 192

def publicKeyExpandCall : List Op :=
  [scalar (.add 8 0 11) 2, scalar (.add 11 0 10) 2, scalar (.add 10 0 2) 2, .core (.core (.jal 1#5 846#64))]

def publicKeyMultiplyCall : List Op :=
  [scalar (.addi 10 2 64#64) 2, scalar (.add 11 0 2) 2,
    scalar (.auipc 12 8192#64) 4, scalar (.addi 12 12 (-0x6fa#64)) 4, .core (.core (.jal 1#5 2702#64))]

def publicKeyEncodeCall : List Op :=
  [scalar (.add 10 0 8) 2, scalar (.addi 11 2 64#64) 2, .core (.core (.jal 1#5 3894#64))]

def publicKeyReturnCode : List Op := scalar (.addi 10 0 0#64) 2 :: callerLeave 192

def publicKeySaveImage := publicKeyInstructions.take 14
def publicKeyExpandImage := (publicKeyInstructions.drop 14).take 4
def publicKeyMultiplyImage := (publicKeyInstructions.drop 18).take 5
def publicKeyEncodeImage := (publicKeyInstructions.drop 23).take 3
def publicKeyReturnImage := publicKeyInstructions.drop 26

theorem publicKeyImages_decoded :
    publicKeySaveImage.mapM decodeChunk = some publicKeySaveCode ∧
    publicKeyExpandImage.mapM decodeChunk = some publicKeyExpandCall ∧
    publicKeyMultiplyImage.mapM decodeChunk = some publicKeyMultiplyCall ∧
    publicKeyEncodeImage.mapM decodeChunk = some publicKeyEncodeCall ∧
    publicKeyReturnImage.mapM decodeChunk = some publicKeyReturnCode := by decide +kernel

end Crypto.Ed25519.PublicKey.RISCV64
