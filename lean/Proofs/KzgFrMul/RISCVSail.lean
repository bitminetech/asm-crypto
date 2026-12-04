import Proofs.KzgFrMul.RISCVCode
import Proofs.RISCV64.Generated.SailKzgFrMulDecode
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.Kzg.FrMul.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk checkFragment)
open Crypto.RISCV64.SailPort
open LeanRV64D

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8500000 in
theorem image_checked : checkFragment riscvInstructions 0 program = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem operand_forms : (riscvInstructions.all fun chunk => (decodeChunk chunk).any validPoly) = true := by
  decide +kernel

private theorem project_core {width : Nat} {ast : instruction} {op : Op}
    (project : aesInstruction (width, ast) = some (.core op)) : polyInstruction (width, ast) = some op := by
  unfold aesInstruction at project
  split at project
  · cases project
  · cases project
  · cases project
  · cases project
  · cases h : polyInstruction (width, ast) with
    | none => simp [h] at project
    | some legacy => simpa [h] using project

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8500000 in
private theorem decoder_agreement : (riscvInstructions.all fun chunk => decide
    (Crypto.AES128CTR.RISCV64.decodeChunk chunk = (decodeChunk chunk).map Crypto.AES128CTR.RISCV64.Op.core)) = true := by
  decide +kernel

theorem sail_certificate (machine : RegisterMachine) (idx : Nat) (profile : DecodeProfile machine)
    (within : idx < riscvInstructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk riscvInstructions machine idx := by
  have index : idx ∈ checkedKzgFrMulStarts := by
    rw [← Option.some.inj kzgfrmulDecodeStartsComplete]
    exact List.mem_range.mpr within
  obtain ⟨width, ast, legacy, decoded, project, agreement⟩ := kzgfrmulDecodeAtStarts machine profile idx index
  have member : riscvInstructions[idx]! ∈ riscvInstructions := by
    rw [getElem!_pos riscvInstructions idx within]
    exact List.getElem_mem within
  have fromPoly := List.all_eq_true.mp decoder_agreement riscvInstructions[idx]! member
  simp only [decide_eq_true_eq] at fromPoly
  have matching := fromPoly.symm.trans agreement
  cases found : decodeChunk riscvInstructions[idx]! with
  | none =>
    rw [found] at matching
    cases matching
  | some op =>
    rw [found] at matching
    have same : Crypto.AES128CTR.RISCV64.Op.core op = legacy := Option.some.inj matching
    have projected : aesInstruction (width, ast) = some (.core op) := by simpa only [← same] using project
    exact ⟨width, ast, op, decoded, project_core projected, found⟩

end Crypto.Kzg.FrMul.RISCV64
