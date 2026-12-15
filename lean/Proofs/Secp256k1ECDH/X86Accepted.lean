import Proofs.Secp256k1ECDH.X86Prefix
import Proofs.Secp256k1ECDH.X86SuccessReplay
import Proofs.Secp256k1PointAffine.X86TraceBound

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1.PointMul.X86_64 (restoreCode)

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

def acceptedBound : Nat := LiftX.X86_64.stepBound + 32 + gate.length + setupMul.length +
  Child.multiply.arguments.length + 1 + PointMul.X86_64.instructionBound +
  Child.affine.arguments.length + 1 + PointAffine.X86_64.stepBound + serializeCode.length + restoreCode.length

/-- The accepted native path returns the compressed shared point within a fixed bound. -/
theorem accepted_execution {base : Val} {a : Authority} {s : Cpu}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (lit : TableValues base s)
    (extents : AffineCodeExtents base) (yes : valid (inputValue s) = true) :
    ∃ out events, LinkedReplay (family base) a s events out ∧ SuccessReturn s out ∧
      (∀ i : Fin 33, out.mem.read (s.regs.get .rdx + BitVec.ofNat 64 i.val) =
        ((shared (inputValue s) (peerPoint s)).get i).toBitVec) ∧ events.length ≤ acceptedBound := by
  obtain ⟨mulOut, mulEvents, mulPath, mulResult, mulBound⟩ := run_mul c place lit yes
  have prefixPath := (mul_call_replay c yes).append mulPath
  have callPath := affine_call_replay c place yes mulResult prefixPath
  let inv := affine_child_invocation c place lit extents yes mulResult prefixPath
  obtain ⟨powered, child, affinePath, affineResult, _⟩ := inv.execute
  have affineLinked := embed_affine affinePath
  have through := callPath.append affineLinked
  obtain ⟨finishPath, result, bytes⟩ := success_finish_replay c place yes mulResult inv affineResult through
  refine ⟨_, _, through.append finishPath, result, bytes, ?_⟩
  have affineBound := PointAffine.X86_64.transcript_bound (affineEntered mulOut) powered child
  simp only [List.length_append, parent_trace_length, Child.events, List.length_singleton]
  have := c.count
  unfold acceptedBound
  omega

end Crypto.Secp256k1.ECDH.X86_64
