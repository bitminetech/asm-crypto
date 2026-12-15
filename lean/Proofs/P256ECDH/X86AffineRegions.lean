import Proofs.P256ECDH.X86AffineEntry
import Proofs.P256PointAffine.X86Invocation

namespace Crypto.P256.ECDH.X86_64

open Crypto.P256.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice stackRegion)

set_option maxRecDepth 23000
set_option maxHeartbeats 2100000

/-- The affine callee's four buffers are exact slices of the outer frame. -/
theorem affine_regions {base : Val} {a : Authority} {s t : Cpu} {p : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (yes : valid (inputValue s) = true)
    (r : PointMul.X86_64.Result (mulEntered s) t p) :
    PointAffine.X86_64.stackBuffer (affineEntered t) = regionSlice (frame s) 608 304 ∧
    PointAffine.X86_64.returnBuffer (affineEntered t) = regionSlice (frame s) 912 8 ∧
    PointAffine.X86_64.inputBuffer (affineEntered t) = regionSlice (frame s) 1048 96 ∧
    PointAffine.X86_64.outputBuffer (affineEntered t) = regionSlice (frame s) 1144 64 := by
  have e := enter_affine c place yes r
  have sp := mul_return_stack c place yes r
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold PointAffine.X86_64.stackBuffer frame stackRegion regionSlice
    apply congrArg (fun p => (⟨p, 304⟩ : Region))
    rw [e.stack, sp]
    change s.regs.get .rsp - 344#64 - 8#64 - 304#64 = s.regs.get .rsp - 1264#64 + 608#64
    bv_omega
  · exact congrArg (fun p => (⟨p, 8⟩ : Region)) (e.stack.trans (call_stack sp))
  · exact congrArg (fun p => (⟨p, 96⟩ : Region)) (e.first.trans (local_address sp 128))
  · exact congrArg (fun p => (⟨p, 64⟩ : Region)) (e.result.trans (local_address sp 224))

/-- The affine callee's modulus and exponent tables are slices of the pinned table. -/
theorem affine_tables (base : Val) :
    PointAffine.X86_64.modulusTable (affineBase base) = regionSlice (constants base) 0 72 ∧
    PointAffine.X86_64.exponentTable (affineBase base) = regionSlice (constants base) 304 32 := by
  constructor
  · unfold PointAffine.X86_64.modulusTable affineBase constants regionSlice
    change (⟨base + 7760#64 + 1576#64, 72⟩ : Region) = ⟨base + 9336#64 + 0#64, 72⟩
    rw [BitVec.add_zero, BitVec.add_assoc]
    rfl
  · unfold PointAffine.X86_64.exponentTable affineBase constants regionSlice
    change (⟨base + 7760#64 + 1880#64, 32⟩ : Region) = ⟨base + 9336#64 + 304#64, 32⟩
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl

end Crypto.P256.ECDH.X86_64
