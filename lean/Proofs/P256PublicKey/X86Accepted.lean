import Proofs.P256PublicKey.X86SuccessReplay
import Proofs.P256PointAffine.X86TraceBound

namespace Crypto.P256.PublicKey.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointMul.X86_64 (restoreCode)

set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

theorem parent_trace_length (ops : List Instr) (s : Cpu) : (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [parentTrace, List.length_cons, ih]

def acceptedBound : Nat := openingCode.length + gate.length + setupMul.length +
  Child.multiply.arguments.length + 1 + PointMul.X86_64.instructionBound +
  Child.affine.arguments.length + 1 + PointAffine.X86_64.stepBound + serializeCode.length + restoreCode.length

/-- The accepted native path returns the local public-key encoding within a fixed bound. -/
theorem accepted_execution {base : Val} {a : Authority} {s : Cpu}
    (c : Entry base a s) (place : Placement base a s) (lit : TableValues base s)
    (extents : AffineCodeExtents base) (yes : valid (inputValue s) = true) :
    ∃ out events, LinkedReplay (family base) a s events out ∧ SuccessReturn s out ∧
      (∀ i : Fin 65, out.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) =
        ((encode (PointAffine.reference ⟨(PointMul.reference (inputValue s) generator).x,
          (PointMul.reference (inputValue s) generator).y,
          (PointMul.reference (inputValue s) generator).z⟩)).get i).toBitVec) ∧ events.length ≤ acceptedBound := by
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
  unfold acceptedBound
  omega

end Crypto.P256.PublicKey.X86_64
