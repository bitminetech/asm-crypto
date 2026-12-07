import Proofs.BlsFp2Sqrt.ARMDispatch
import Proofs.BlsFp2Inverse.ARMScalar

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (fieldRegion fieldValue)
open Crypto.BlsFp2Inverse.ARM64 (ScalarResult)

private def scalarAnchor (base : Address) : Address := base - 176#64

private theorem product_at (base : Address) :
    BlsFp2Inverse.ARM64.operationAt .multiply (scalarAnchor base) = mulAt base := by
  unfold scalarAnchor BlsFp2Inverse.ARM64.operationAt mulAt atDelta
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem addition_at (base : Address) :
    BlsFp2Inverse.ARM64.operationAt .add (scalarAnchor base) = addAt base := by
  unfold scalarAnchor BlsFp2Inverse.ARM64.operationAt addAt atDelta
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem product_image (base : Address) :
    BlsFp2Inverse.ARM64.imageAt (scalarAnchor base) .multiply = imageAt base .multiply := by
  change BlsFpMul.ARM64.image (BlsFp2Inverse.ARM64.operationAt .multiply (scalarAnchor base)) =
    BlsFpMul.ARM64.image (mulAt base)
  rw [product_at]

private theorem addition_image (base : Address) :
    BlsFp2Inverse.ARM64.imageAt (scalarAnchor base) .add = imageAt base .addition := by
  change BlsFpAdd.ARM64.program (BlsFp2Inverse.ARM64.operationAt .add (scalarAnchor base)) =
    BlsFpAdd.ARM64.program (addAt base)
  rw [addition_at]

theorem product_run {base : Address} {s : State} (pc : s.pc = mulAt base)
    (loaded : (imageAt base .multiply).CodeLoaded s.mem) (live : s.status = .Running)
    (ops : BlsFpMul.ARM64.Operands s) (valid : (fieldRegion (s.readReg64 .x0)).Valid) :
    let out := runDecoded BlsFpMul.ARM64.code s
    ∃ events, Replay (imageAt base .multiply) s BlsFpMul.ARM64.code events out ∧
      LinkedExecution (imageAt base) s events out ∧
      Nonempty (ScalarResult s out (BlsFpMul.ARM64.frameMemory s)
        (BlsFpMul.referenceValue (fieldValue s.mem (s.readReg64 .x1))
          (fieldValue s.mem (s.readReg64 .x2)))) := by
  obtain ⟨events, walk, _, result⟩ := BlsFp2Inverse.ARM64.mul_run
    (base := scalarAnchor base) ((product_at base).symm ▸ pc)
    ((product_image base).symm ▸ loaded) live ops valid
  rw [product_image] at walk
  exact ⟨events, walk, replay_linked (routine := Image.multiply) walk
    (checkStraightLine_permitted BlsFpMul.ARM64.image_decodes), result⟩

theorem addition_run {base : Address} {s : State} (pc : s.pc = addAt base)
    (loaded : (imageAt base .addition).CodeLoaded s.mem) (live : s.status = .Running)
    (ops : BlsFpAdd.ARM64.Operands s) (valid : (fieldRegion (s.readReg64 .x0)).Valid) :
    let out := runDecoded BlsFpAdd.ARM64.code s
    ∃ events, Replay (imageAt base .addition) s BlsFpAdd.ARM64.code events out ∧
      LinkedExecution (imageAt base) s events out ∧
      Nonempty (ScalarResult s out s.mem
        ((fieldValue s.mem (s.readReg64 .x1) + fieldValue s.mem (s.readReg64 .x2)) % modulus)) := by
  obtain ⟨events, walk, _, result⟩ := BlsFp2Inverse.ARM64.add_run
    (base := scalarAnchor base) ((addition_at base).symm ▸ pc)
    ((addition_image base).symm ▸ loaded) live ops valid
  rw [addition_image] at walk
  have code : Crypto.Poly1305.ARM64.checkStraightLine BlsFpAdd.ARM64.program 0
      BlsFpAdd.ARM64.code = true := by decide +kernel
  exact ⟨events, walk, replay_linked (routine := Image.addition) walk
    (checkStraightLine_permitted code), result⟩

end Crypto.BlsFp2Sqrt.ARM64
