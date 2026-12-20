import Proofs.KzgVerifyBlobKzgProofBatch.ARMReplay

set_option autoImplicit false
set_option maxRecDepth 32000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
open Crypto.KzgVerifyBlobKzgProofBatch.Image

/-- Avoid repeatedly reducing the left-associated array appends during
kernel checks of instruction offsets near the end of the wrapper. -/
def compact (base : BitVec 64) : Arm64.Program :=
  {Arm64.Program.ofSvc Arm64.noSyscalls with
    base := base
    code := arm64Instructions.flatMap fun chunk => chunk.toList.map UInt8.toBitVec}

private theorem flatten (xs : List (Array UInt8)) (acc : Array UInt8) :
    (xs.foldl (· ++ ·) acc).toList.map UInt8.toBitVec =
    acc.toList.map UInt8.toBitVec ++ xs.flatMap (fun chunk => chunk.toList.map UInt8.toBitVec) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp

theorem compact_image : image = compact := by
  funext base
  unfold image Crypto.Poly1305.ARM64.routineImage Crypto.HMACSHA256.ARM64.programAt compact
  dsimp only
  rw [flatten]
  rfl

#print axioms compact_image
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64
