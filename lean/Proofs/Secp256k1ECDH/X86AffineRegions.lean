import Proofs.Secp256k1ECDH.X86AffineEntry
import Proofs.Secp256k1PointAffine.X86Invocation

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice stackRegion)

set_option maxRecDepth 23000
set_option maxHeartbeats 2100000

/-- The affine callee's four buffers are exact slices of the outer frame. -/
theorem affine_regions {base : Val} {a : Authority} {s t : Cpu} {p : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t p) :
    PointAffine.X86_64.stackBuffer (affineEntered t) = regionSlice (frame s) 576 336 ∧
    PointAffine.X86_64.returnBuffer (affineEntered t) = regionSlice (frame s) 912 8 ∧
    PointAffine.X86_64.inputBuffer (affineEntered t) = regionSlice (frame s) 1048 96 ∧
    PointAffine.X86_64.outputBuffer (affineEntered t) = regionSlice (frame s) 1144 64 := by
  have e := enter_affine c place yes r
  have sp := mul_return_stack c place yes r
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PointAffine.X86_64.stackBuffer frame stackRegion regionSlice
    apply congrArg (fun p => (⟨p, 336⟩ : Region))
    rw [e.stack, sp]
    change s.regs.get .rsp - 344#64 - 8#64 - 336#64 = s.regs.get .rsp - 1264#64 + 576#64
    bv_omega
  · exact congrArg (fun p => (⟨p, 8⟩ : Region)) (e.stack.trans (call_stack sp))
  · exact congrArg (fun p => (⟨p, 96⟩ : Region)) (e.first.trans (local_address sp 128))
  · exact congrArg (fun p => (⟨p, 64⟩ : Region)) (e.result.trans (local_address sp 224))

/-- The affine callee's modulus and exponent tables are slices of the pinned table. -/
theorem affine_tables (base : Val) :
    PointAffine.X86_64.modulusTable (affineBase base) = regionSlice (constants base) 0 104 ∧
    PointAffine.X86_64.exponentTable (affineBase base) = regionSlice (constants base) 336 32 := by
  constructor
  · unfold PointAffine.X86_64.modulusTable affineBase constants regionSlice
    change (⟨base + 7120#64 + 1624#64, 104⟩ : Region) = ⟨base + 8744#64 + 0#64, 104⟩
    rw [BitVec.add_zero, BitVec.add_assoc]
    rfl
  · unfold PointAffine.X86_64.exponentTable affineBase constants regionSlice
    change (⟨base + 7120#64 + 1960#64, 32⟩ : Region) = ⟨base + 8744#64 + 336#64, 32⟩
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Crypto.Secp256k1.ECDH.X86_64
