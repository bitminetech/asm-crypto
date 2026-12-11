import Proofs.BlsFpFromBytes64.RISCVCode
import Proofs.BlsFpMul.RISCVStandardSail
import Proofs.BlsFpAdd.RISCVStandardEntryPath
import Proofs.RISCV64.Generated.SailBlsFpFromBytes64Decode

namespace Crypto.BlsFpFromBytes64.RISCV64

open LeanRV64D Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage)

theorem wrapper_sail : CheckedSailImage riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply blsfpfrombytes64DecodeAtStarts machine profile offset
  rw [← Option.some.inj blsfpfrombytes64DecodeStartsComplete]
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
    (Crypto.BlsFpMul.Standard.riscvInstructions.all fun c =>
      decide (decodeChunk c = (Crypto.Poly1305.RISCV64.decodeChunk c).map .core)) = true := by
  decide +kernel

set_option maxRecDepth 35000 in
set_option maxHeartbeats 15000000 in
theorem multiplication_sail : CheckedSailImage Crypto.BlsFpMul.Standard.riscvInstructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile idx within
  obtain ⟨width, ast, op, decoded, project, legacy⟩ :=
    Crypto.BlsFpMul.RISCV64.StandardCall.sail_certificate machine idx profile within
  have member : Crypto.BlsFpMul.Standard.riscvInstructions[idx]! ∈ Crypto.BlsFpMul.Standard.riscvInstructions := by
    rw [getElem!_pos Crypto.BlsFpMul.Standard.riscvInstructions idx within]
    exact List.getElem_mem within
  have same := List.all_eq_true.mp montgomery_decoder _ member
  simp only [decide_eq_true_eq] at same
  refine ⟨width, ast, .core op, decoded, aes_of_poly project, ?_⟩
  rw [same, legacy]
  rfl

end Crypto.BlsFpFromBytes64.RISCV64
