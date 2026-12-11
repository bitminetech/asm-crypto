import Models.Ed25519FePowImage
import Models.Ed25519FeMulImage
import Proofs.Ed25519PublicKey.RISCV64PowerImages

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64
  (snapshotCode decodeNative NativeOp powerOutputCode)

def squareCall : List Op :=
  [scalar (.addi 12 2 64#64) 2, scalar (.addi 10 2 32#64) 2, scalar (.addi 11 2 32#64) 2,
    .core (.core (.jal 1#5 324#64))]

def productCall : List Op :=
  [scalar (.addi 12 2 32#64) 2, scalar (.addi 10 2 64#64) 2, scalar (.add 11 0 2) 2,
    .core (.core (.jal 1#5 290#64))]

def scalarNative (scalarOp : Crypto.RISCV64.Op) (width : Nat) : NativeOp :=
  .core (.core (.core (scalar scalarOp width)))

def exponentTest : List NativeOp :=
  [scalarNative (.srli 5 9 6#6) 4, scalarNative (.slli 5 5 3#6) 2, scalarNative (.add 5 5 18) 2,
    scalarNative (.load .double 5 5 0#64) 4, .core (.shiftRight 5#5 5#5 9#5), scalarNative (.andi 5 5 1#64) 4,
    scalarNative (.branch .eq 5 0 16#64) 4]

def powerSquareCopy : List Op := (List.range 4).flatMap fun i =>
  [scalar (.load .double 5 2 (BitVec.ofNat 64 (64 + 8 * i))) 2,
    scalar (.store .double 5 2 (BitVec.ofNat 64 (32 + 8 * i))) 2]

def exponentLatch : List NativeOp :=
  [scalarNative (.addi 9 9 (-1#64)) 2, .core (.core (.branchNonnegative 9#5 (-64#64)))]

def decodeJoin (bytes : Array UInt8) : Option (BitVec 64) :=
  if bytes = #[0x09, 0xa8] then some 18#64 else none

def joinInstruction : Nat × LeanRV64D.instruction → Option (BitVec 64)
  | (2, .C_J immediate) => some (immediate.signExtend 64 <<< 1)
  | _ => none

def powerReturnCode := callerLeave 96

def powerSetup : List Op := callerEnter 96 ++
  [scalar (.add 8 0 12) 2, scalar (.add 18 0 11) 2] ++ snapshotCode 10#5 0 4 ++
  [scalar (.addi 5 0 1#64) 2, scalar (.store .double 5 2 32#64) 2,
    scalar (.store .double 0 2 40#64) 2, scalar (.store .double 0 2 48#64) 2,
    scalar (.store .double 0 2 56#64) 2, scalar (.addi 9 0 254#64) 4]

def successStatus : Op := scalar (.addi 10 0 0#64) 2

private def chunks (first count : Nat) := (instructions.drop first).take count

set_option maxRecDepth 8192 in
theorem power_decodes :
    (chunks 0 30).mapM decodeChunk = some powerSetup ∧
    (chunks 30 4).mapM decodeChunk = some squareCall ∧
    (chunks 34 7).mapM decodeNative = some exponentTest ∧
    (chunks 41 4).mapM decodeChunk = some productCall ∧
    decodeJoin instructions[45]! = some 18#64 ∧
    (chunks 46 8).mapM decodeChunk = some powerSquareCopy ∧
    (chunks 54 2).mapM decodeNative = some exponentLatch ∧
    (chunks 56 8).mapM decodeChunk = some powerOutputCode ∧
    (chunks 64 1).mapM decodeChunk = some [successStatus] ∧
    (instructions.drop 65).mapM decodeChunk = some powerReturnCode := by
  decide +kernel

theorem multiplier_bytes : multiplierInstructions = Crypto.Ed25519.FeMul.RISCV64.instructions := rfl

theorem multiplier_suffix : multiplierFetchSuffix = Crypto.Ed25519.FeMul.RISCV64.returnFetchSuffix := rfl

end Crypto.Ed25519.FePow.RISCV64
