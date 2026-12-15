import Proofs.KzgBatchInverse.RISCVBlocks

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



theorem addressStart_checked (entry : CPU) : checkFragment (imagesAt entry) .main 78 addresses = true := by
  change checkFragment (Crypto.RISCV64.Linked.Images.mk (Image := Part) (fun _ => Image.riscvInstructions)
    (fun _ => 0) (fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk)) .main 78 addresses = true
  decide +kernel

theorem cache_checked (entry : CPU) : checkFragment (imagesAt entry) .main 88 (copyBlock .output) = true := by
  change checkFragment (Crypto.RISCV64.Linked.Images.mk (Image := Part) (fun _ => Image.riscvInstructions)
    (fun _ => 0) (fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk)) .main 88 (copyBlock .output) = true
  decide +kernel

theorem scanStart_checked (entry : CPU) : checkFragment (imagesAt entry) .main 112 testForward = true := by
  change checkFragment (Crypto.RISCV64.Linked.Images.mk (Image := Part) (fun _ => Image.riscvInstructions)
    (fun _ => 0) (fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk)) .main 112 testForward = true
  decide +kernel

theorem retreat_checked (entry : CPU) : checkFragment (imagesAt entry) .main 186 retreat = true := by
  change checkFragment (Crypto.RISCV64.Linked.Images.mk (Image := Part) (fun _ => Image.riscvInstructions)
    (fun _ => 0) (fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk)) .main 186 retreat = true
  decide +kernel

theorem addressEnd_checked (entry : CPU) : checkFragment (imagesAt entry) .main 188 addresses = true := by
  change checkFragment (Crypto.RISCV64.Linked.Images.mk (Image := Part) (fun _ => Image.riscvInstructions)
    (fun _ => 0) (fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk)) .main 188 addresses = true
  decide +kernel

theorem scanEnd_checked (entry : CPU) : checkFragment (imagesAt entry) .main 198 testBack = true := by
  change checkFragment (Crypto.RISCV64.Linked.Images.mk (Image := Part) (fun _ => Image.riscvInstructions)
    (fun _ => 0) (fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk)) .main 198 testBack = true
  decide +kernel

theorem keepInverse_checked (entry : CPU) : checkFragment (imagesAt entry) .main 292 (copyBlock .inverse) = true := by
  change checkFragment (Crypto.RISCV64.Linked.Images.mk (Image := Part) (fun _ => Image.riscvInstructions)
    (fun _ => 0) (fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk)) .main 292 (copyBlock .inverse) = true
  decide +kernel

theorem keepProduct_checked (entry : CPU) : checkFragment (imagesAt entry) .main 154 (copyBlock .product) = true := by
  rw [← copy_bytes.2.2.1]
  exact (fragments entry).saveProductOK

theorem emit_checked (entry : CPU) : checkFragment (imagesAt entry) .main 258 (copyBlock .output) = true := by
  rw [← copy_bytes.2.1]
  exact (fragments entry).saveOutputOK

end Crypto.Kzg.BatchInverse.RISCV64
