import Proofs.SHA512Block.RISCV64WideFrame
import Models.Ed25519PublicKeyImage

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.SHA512Block.RISCV64 (wideEnter wideLeave)
open Crypto.Poly1305.RISCV64 (decodeChunk callerEnter callerLeave)

set_option maxRecDepth 16384 in
theorem pointAddFrame_decodes :
    (Ed25519PublicKeyImage.RISCV64.point_add.take 14).mapM decodeChunk = some (wideEnter 576) ∧
      (Ed25519PublicKeyImage.RISCV64.point_add.drop
      (Ed25519PublicKeyImage.RISCV64.point_add.length - 15)).mapM decodeChunk = some (wideLeave 576) := by
  decide +kernel


set_option maxRecDepth 16384 in
theorem pointDoubleFrame_decodes :
    (Ed25519PublicKeyImage.RISCV64.point_double.take 14).mapM decodeChunk = some (callerEnter 384) ∧
      (Ed25519PublicKeyImage.RISCV64.point_double.drop
        (Ed25519PublicKeyImage.RISCV64.point_double.length - 15)).mapM decodeChunk =
        some (callerLeave 384) := by decide +kernel

set_option maxRecDepth 16384 in
theorem publicKeyFrame_decodes :
    (Ed25519PublicKeyImage.RISCV64.public_key.take 14).mapM decodeChunk = some (callerEnter 192) ∧
      (Ed25519PublicKeyImage.RISCV64.public_key.drop (Ed25519PublicKeyImage.RISCV64.public_key.length - 15)).mapM decodeChunk = some (callerLeave 192) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem expandFrame_decodes :
    (Ed25519PublicKeyImage.RISCV64.expand.take 14).mapM decodeChunk = some (callerEnter 64) ∧
      (Ed25519PublicKeyImage.RISCV64.expand.drop (Ed25519PublicKeyImage.RISCV64.expand.length - 15)).mapM decodeChunk = some (callerLeave 64) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem pointMulFrame_decodes :
    (Ed25519PublicKeyImage.RISCV64.point_mul.take 14).mapM decodeChunk = some (callerEnter 384) ∧
      (Ed25519PublicKeyImage.RISCV64.point_mul.drop (Ed25519PublicKeyImage.RISCV64.point_mul.length - 15)).mapM decodeChunk = some (callerLeave 384) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem pointEncodeFrame_decodes :
    (Ed25519PublicKeyImage.RISCV64.point_encode.take 14).mapM decodeChunk = some (callerEnter 96) ∧
      (Ed25519PublicKeyImage.RISCV64.point_encode.drop (Ed25519PublicKeyImage.RISCV64.point_encode.length - 15)).mapM decodeChunk = some (callerLeave 96) := by
  decide +kernel

set_option maxRecDepth 16384 in
theorem fieldPowFrame_decodes :
    (Ed25519PublicKeyImage.RISCV64.fe_pow.take 14).mapM decodeChunk = some (callerEnter 64) ∧
      (Ed25519PublicKeyImage.RISCV64.fe_pow.drop (Ed25519PublicKeyImage.RISCV64.fe_pow.length - 15)).mapM decodeChunk = some (callerLeave 64) := by
  decide +kernel

end Crypto.Ed25519.PublicKey.RISCV64
