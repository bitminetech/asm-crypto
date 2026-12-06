import Proofs.Ed25519PublicKey.RISCV64PowerControl
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64

def powerEntryCode : List Op := callerEnter 64 ++
  [scalar (.add 8 0 10) 2, scalar (.add 18 0 12) 2] ++ snapshotCode 11#5 0 4 ++
  [scalar (.addi 5 0 1#64) 2, scalar (.store .double 5 2 32#64) 2,
    scalar (.store .double 0 2 40#64) 2, scalar (.store .double 0 2 48#64) 2,
    scalar (.store .double 0 2 56#64) 2, scalar (.addi 9 0 254#64) 4]

def powerWriteWord (i : Nat) : List Op :=
  [scalar (.load .double 5 2 (BitVec.ofNat 64 (32 + 8 * i))) 2,
    scalar (.store .double 5 8 (BitVec.ofNat 64 (8 * i))) 4]

def powerOutputCode := (List.range 4).flatMap powerWriteWord
def powerReturnCode := callerLeave 64

def powerEntryImage := powerInstructions.take 30
def powerOutputImage := (powerInstructions.drop 47).take 8
def powerReturnImage := powerInstructions.drop 55

def powerEntered (s : CPU) := execute powerEntryCode s

theorem powerBoundary_decodes : powerEntryImage.mapM decodeChunk = some powerEntryCode ∧
    powerOutputImage.mapM decodeChunk = some powerOutputCode ∧
    powerReturnImage.mapM decodeChunk = some powerReturnCode := by decide +kernel

end Crypto.Ed25519.PublicKey.RISCV64
