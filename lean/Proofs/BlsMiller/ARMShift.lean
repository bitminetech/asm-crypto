import Proofs.BlsMiller.ARMResources

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 900000
namespace Crypto.BlsMiller.ARM64

open Crypto.Poly1305 (Word)

private def data (bytes : List (Array UInt8)) :=
  (bytes.foldl (· ++ ·) #[]).toList.map UInt8.toBitVec

private def multiplied :=
  (BlsFp2MulStandard.Image.arm64Instructions.flatMap Array.toList).toArray.toList.map UInt8.toBitVec

private theorem through {α : Type} (middle : α) {a b : α} (x : a = middle) (y : b = middle) :
    a = b := x.trans y.symm

theorem image_shift (k : Bool) (base : Word) (i : Image k) :
    (program k base i).base = (extent k base i).base ∧
    (program k base i).code = (program k 0#64 i).code ∧
    (extent k base i).bytes = (extent k 0#64 i).bytes := by
  cases i with
  | main => cases k <;> exact ⟨rfl,rfl,rfl⟩
  | addition _ j =>
    cases j with
    | wrapper => exact ⟨rfl,through (data BlsFp2AddStandard.Image.arm64Instructions) rfl rfl,through 64 rfl rfl⟩
    | scalar => exact ⟨rfl,through (data BlsFpAdd.StandardImage.arm64Instructions) rfl rfl,through 156 rfl rfl⟩
  | subtract j =>
    cases j with
    | wrapper => exact ⟨rfl,through (data BlsFp2SubStandard.Image.arm64Instructions) rfl rfl,through 64 rfl rfl⟩
    | scalar => exact ⟨rfl,through (data BlsFpSub.StandardImage.arm64Instructions) rfl rfl,through 152 rfl rfl⟩
  | scale j =>
    cases j with
    | wrapper => exact ⟨rfl,through (data BlsFp2MulFpStandard.Image.arm64Instructions) rfl rfl,through 64 rfl rfl⟩
    | scalar => exact ⟨rfl,through (data BlsFpMul.Standard.arm64Instructions) rfl rfl,through 1824 rfl rfl⟩
  | multiply => exact ⟨rfl,through multiplied rfl rfl,through 4720 rfl rfl⟩
  | neg => exact ⟨rfl,through (data BlsFp2NegStandard.arm64Instructions) rfl rfl,through 240 rfl rfl⟩
  | square j =>
    cases j with
    | wrapper => exact ⟨rfl,through (data BlsFp2SquareStandard.Image.arm64Instructions) rfl rfl,through 152 rfl rfl⟩
    | addition => exact ⟨rfl,through (data BlsFpAdd.StandardImage.arm64Instructions) rfl rfl,through 156 rfl rfl⟩
    | subtract => exact ⟨rfl,through (data BlsFpSub.StandardImage.arm64Instructions) rfl rfl,through 152 rfl rfl⟩
    | multiply => exact ⟨rfl,through (data BlsFpMul.Standard.arm64Instructions) rfl rfl,through 1824 rfl rfl⟩
  | sum _ j =>
    cases j with
    | wrapper => exact ⟨rfl,through (data BlsG2Add.arm64Instructions) rfl rfl,through 1268 rfl rfl⟩
    | child r =>
      cases r with
      | wrapper => exact ⟨rfl,through (data BlsG2Double.arm64Instructions) rfl rfl,through 812 rfl rfl⟩
      | add => exact ⟨rfl,through (data BlsFp2AddStandard.Image.arm64Instructions) rfl rfl,through 64 rfl rfl⟩
      | sub => exact ⟨rfl,through (data BlsFp2SubStandard.Image.arm64Instructions) rfl rfl,through 64 rfl rfl⟩
      | square => exact ⟨rfl,through (data BlsFp2SquareStandard.Image.arm64Instructions) rfl rfl,through 152 rfl rfl⟩
      | mul => exact ⟨rfl,through multiplied rfl rfl,through 4720 rfl rfl⟩
      | squareAdd => exact ⟨rfl,through (data BlsFpAdd.StandardImage.arm64Instructions) rfl rfl,through 156 rfl rfl⟩
      | squareSub => exact ⟨rfl,through (data BlsFpSub.StandardImage.arm64Instructions) rfl rfl,through 152 rfl rfl⟩
      | squareMul => exact ⟨rfl,through (data BlsFpMul.Standard.arm64Instructions) rfl rfl,through 1824 rfl rfl⟩

#print axioms image_shift

end Crypto.BlsMiller.ARM64
