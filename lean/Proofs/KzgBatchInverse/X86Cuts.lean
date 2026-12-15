import Proofs.KzgBatchInverse.X86Blocks

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)



theorem addressStart_checked (adx : Bool) : checkFragment adx 76 addresses = true := by
  cases adx <;> decide +kernel

theorem cache_checked (adx : Bool) : checkFragment adx 90 (copyBlock .output) = true := by
  cases adx <;> decide +kernel

theorem scanStart_checked (adx : Bool) : checkFragment adx 124 testForward = true := by
  cases adx <;> decide +kernel

theorem retreat_checked (adx : Bool) : checkFragment adx 229 retreat = true := by
  cases adx <;> decide +kernel

theorem addressEnd_checked (adx : Bool) : checkFragment adx 233 addresses = true := by
  cases adx <;> decide +kernel

theorem scanEnd_checked (adx : Bool) : checkFragment adx 247 testBack = true := by
  cases adx <;> decide +kernel

theorem keepInverse_checked (adx : Bool) : checkFragment adx 351 (copyBlock .inverse) = true := by
  cases adx <;> decide +kernel

theorem keepProduct_checked (adx : Bool) : checkFragment adx 158 (copyBlock .product) = true := by
  rw [← copy_bytes.2.2.1]
  exact (fragments adx).saveProductOK

theorem emit_checked (adx : Bool) : checkFragment adx 300 (copyBlock .output) = true := by
  rw [← copy_bytes.2.1]
  exact (fragments adx).saveOutputOK

end Crypto.Kzg.BatchInverse.X86_64
