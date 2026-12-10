import Proofs.BlsFpSqrt.ARMStandardPowerView
import Proofs.BlsFpSqrt.ARMStandardImageLength
import Proofs.BlsFpPow.ARMStandardSerial
import Proofs.BlsFpSqrt.ARMStandardView
namespace Crypto.BlsFpSqrt.ARM64.Standard
set_option maxRecDepth 2000
set_option maxHeartbeats 300000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restrictPerm restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpPow.ARM64.Standard (wrapperArea productArea)
open Classical

theorem code_held {base : Address} (c : Invocation base) (i : Crypto.BlsFpPow.ARM64.Standard.Image)
    (j : Nat) (bound : j < (Crypto.BlsFpPow.ARM64.Standard.imageAt (powAt base) i).code.length) :
    (powerScope base c.cpu).protected
      ((Crypto.BlsFpPow.ARM64.Standard.imageAt (powAt base) i).base + BitVec.ofNat 64 j) := by
  cases i
  · refine .inl (.inl (.inl (caller_region_contains_offset (wrapperArea (powAt base)) (c.codeValid .power) j ?_)))
    exact bound
  · have valid : (productArea (powAt base)).Valid := by
      simpa only [productArea, nested_product_address] using c.codeValid .multiply
    refine .inl (.inl (.inr (caller_region_contains_offset (productArea (powAt base)) valid j ?_)))
    change j < 1824
    change j < (Crypto.BlsFpMul.ARM64.StandardPublic.program (Crypto.BlsFpPow.ARM64.Standard.productBase (powAt base))).code.length at bound
    have size (addr : Address) : (Crypto.BlsFpMul.ARM64.StandardPublic.program addr).code.length = 1824 := by
      simpa only [Crypto.BlsFpMul.ARM64.StandardPublic.program, Crypto.Poly1305.ARM64.routineImage,
        Crypto.HMACSHA256.ARM64.programAt] using product_length
    rwa [size] at bound



end Crypto.BlsFpSqrt.ARM64.Standard
