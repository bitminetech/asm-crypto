import Proofs.BlsFp2Mul.RISCVCode
import Proofs.BlsFpMul.RISCVSail
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailBlsFp2MulDecode

namespace Crypto.BlsFp2Mul.RISCV64

open LeanRV64D
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)
open Crypto.AES128CTR.RISCV64 (decodeChunk)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfp2mulDecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfp2mulDecodeStartsComplete]
  exact List.mem_range.mpr fits

private theorem aes_of_poly {width : Nat} {ast : instruction} {op : Crypto.Poly1305.RISCV64.Op}
    (project : polyInstruction (width, ast) = some op) :
    aesInstruction (width, ast) = some (.core op) := by
  unfold aesInstruction
  split
  next off r d eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, scalar, scalarOp] at project
  next r d eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, scalar, scalarOp] at project
  next imm r d eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, scalar, scalarOp] at project
  next off r eq =>
    change ast = _ at eq
    subst ast
    simp [polyInstruction, chachaInstruction, hmacInstruction, expanded, shaInstruction, scalar, scalarOp] at project
  next =>
    rw [project]
    rfl

set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
private theorem montgomery_decoder :
    (Crypto.BlsFpMul.riscvInstructions.all fun c =>
      decide (decodeChunk c = (Crypto.Poly1305.RISCV64.decodeChunk c).map .core)) = true := by
  decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
theorem multiplication_sail : CheckedSailImage Crypto.BlsFpMul.riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile idx within
  obtain ⟨width, ast, op, decoded, project, legacy⟩ :=
    Crypto.BlsFpMul.RISCV64.sail_certificate machine idx profile within
  have member : Crypto.BlsFpMul.riscvInstructions[idx]! ∈ Crypto.BlsFpMul.riscvInstructions := by
    rw [getElem!_pos Crypto.BlsFpMul.riscvInstructions idx within]
    exact List.getElem_mem within
  have same := List.all_eq_true.mp montgomery_decoder _ member
  simp only [decide_eq_true_eq] at same
  refine ⟨width, ast, .core op, decoded, aes_of_poly project, ?_⟩
  rw [same, legacy]
  rfl

end Crypto.BlsFp2Mul.RISCV64
