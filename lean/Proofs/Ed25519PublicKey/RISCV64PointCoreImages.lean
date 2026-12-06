import Proofs.Ed25519PublicKey.RISCV64FrameImages
import Proofs.Ed25519PublicKey.RISCV64PointCalls
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wideEnter wideLeave)

def PointOperation.locals : PointOperation → Nat
  | .addition => 576
  | .doubling => 384

def PointOperation.saveCode : PointOperation → List Op
  | .addition => wideEnter 576
  | .doubling => callerEnter 384

def PointOperation.returnCode : PointOperation → List Op
  | .addition => wideLeave 576
  | .doubling => callerLeave 384

def PointOperation.firstImage (f : PointOperation) := f.code.take 14
def PointOperation.targetImage (f : PointOperation) := (f.code.drop 14).take 1
def PointOperation.returnImage (f : PointOperation) := f.code.drop (f.code.length - 15)

def pointTargetCode : List Op := [scalar (.add 8 0 10) 2]
end Crypto.Ed25519.PublicKey.RISCV64
