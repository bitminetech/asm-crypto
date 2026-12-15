import Proofs.Secp256k1ECDH.X86AffineReference

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

/-- Execute the affine callee with its output tied to the point returned by multiplication. -/
theorem run_affine {base : Val} {a : Authority} {s t : Cpu} {q : PointMul.Point}
    {events : List Crypto.X86_64.Event} [Prefix s] (c : Entry base a s) (place : Placement base a s)
    (lit : TableValues base s) (extents : AffineCodeExtents base)
    (yes : valid (inputValue s) = true) (r : PointMul.X86_64.Result (mulEntered s) t q)
    (path : LinkedReplay (family base) a s events t) :
    ∃ out trace, LinkedReplay (family base) a (affineEntered t) trace out ∧
      PointAffine.X86_64.readPair out (affineEntered t) = PointAffine.reference ⟨q.x, q.y, q.z⟩ ∧
      PointAffine.X86_64.Result (affineEntered t) out
        (affine_child_invocation c place lit extents yes r path).inputPoint := by
  let inv := affine_child_invocation c place lit extents yes r path
  obtain ⟨powered, child, replay, result, _⟩ := inv.execute
  refine ⟨_, _, embed_affine replay, ?_, result⟩
  exact result.output.trans (affine_reference inv (affine_input c place yes r))

end Crypto.Secp256k1.ECDH.X86_64
