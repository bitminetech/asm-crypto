import Models.Ed25519FePowImage
import Proofs.Ed25519PublicKey.RISCV64PowerImages

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64
  (snapshotCode squareCall productCall decodeNative exponentTest exponentLatch powerOutputCode powerReturnCode)

def powerSetup : List Op := callerEnter 64 ++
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
    (chunks 45 2).mapM decodeNative = some exponentLatch ∧
    (chunks 47 8).mapM decodeChunk = some powerOutputCode ∧
    (chunks 55 1).mapM decodeChunk = some [successStatus] ∧
    (instructions.drop 56).mapM decodeChunk = some powerReturnCode := by
  decide +kernel

theorem multiplier_bytes : multiplierInstructions = Ed25519PublicKeyImage.RISCV64.fe_mul := rfl

theorem multiplier_suffix : multiplierFetchSuffix = Ed25519PublicKeyImage.RISCV64.fe_mulFetchSuffix := rfl

end Crypto.Ed25519.FePow.RISCV64
