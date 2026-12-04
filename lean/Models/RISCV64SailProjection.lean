import Models.RISCV64SailDecode
import Models.RISCV64SailStep

namespace Crypto.RISCV64.SailPort

open LeanRV64D LeanRV64D.Functions

def memoryInstruction : Op → Option instruction
  | .load w d b off => some (.Make_instruction_L (.LOAD (off.setWidth 12, .Regidx b, .Regidx d, w == .byte, w.bytes)))
  | .store w r b off => some (.Make_instruction_S (.STORE (off.setWidth 12, .Regidx r, .Regidx b, w.bytes)))
  | _ => none

def represents (i : instruction) (op : Op) : Prop :=
  arithmeticInstruction op = some i ∨ controlInstruction op = some i ∨ memoryInstruction op = some i

private theorem reg_index (r : regidx) : regidx.Regidx (index r) = r := by cases r; rfl

private theorem imm_truncate {n : Nat} (b : BitVec n) (h : n ≤ 64) :
    (b.signExtend 64).setWidth n = b := by
  ext j hj
  simp [BitVec.getElem_setWidth, BitVec.getElem_signExtend, hj, show j < 64 by omega]

private theorem upper_truncate (imm : BitVec 20) :
    ((imm ++ 0#12).signExtend 64).extractLsb' 12 20 = imm := by
  ext j hj
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
    show 12 + j < 64 by omega, show 12 + j < 20 + 12 by omega, show ¬12 + j < 12 by omega,
    decide_true, Bool.true_and, if_true, if_false, Nat.add_sub_cancel_left, BitVec.getLsbD_eq_getElem hj]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 2000000 in
theorem scalar_represents (i : instruction) (op : Op) (h : scalar i = some op) :
    represents i op := by
  unfold scalar at h
  split at h
  case h_22 => exact nomatch h
  case h_19 off r l t =>
    cases t <;> dsimp at h
    case BLT => exact nomatch h
    case BGE => exact nomatch h
    all_goals obtain rfl := Option.some.inj h; cases r; cases l
    case BEQ.Regidx.Regidx rr ll => exact Or.inr (Or.inl (congrArg (fun v : BitVec 13 => some (instruction.Make_instruction_B (instruction_B.BTYPE (v, .Regidx rr, .Regidx ll, .BEQ)))) (imm_truncate off (by decide))))
    case BNE.Regidx.Regidx rr ll => exact Or.inr (Or.inl (congrArg (fun v : BitVec 13 => some (instruction.Make_instruction_B (instruction_B.BTYPE (v, .Regidx rr, .Regidx ll, .BNE)))) (imm_truncate off (by decide))))
    case BLTU.Regidx.Regidx rr ll => exact Or.inr (Or.inl (congrArg (fun v : BitVec 13 => some (instruction.Make_instruction_B (instruction_B.BTYPE (v, .Regidx rr, .Regidx ll, .BLTU)))) (imm_truncate off (by decide))))
    case BGEU.Regidx.Regidx rr ll => exact Or.inr (Or.inl (congrArg (fun v : BitVec 13 => some (instruction.Make_instruction_B (instruction_B.BTYPE (v, .Regidx rr, .Regidx ll, .BGEU)))) (imm_truncate off (by decide))))
  all_goals have hop := Option.some.inj h; subst op
  case h_13 => apply Or.inr; apply Or.inr; simp [memoryInstruction, Width.bytes, imm_truncate, reg_index]
  case h_14 => apply Or.inr; apply Or.inr; simp [memoryInstruction, Width.bytes, imm_truncate, reg_index]
  case h_15 => apply Or.inr; apply Or.inr; simp [memoryInstruction, Width.bytes, imm_truncate, reg_index]
  case h_16 => apply Or.inr; apply Or.inr; simp [memoryInstruction, Width.bytes, imm_truncate, reg_index]
  case h_17 => apply Or.inr; apply Or.inr; simp [memoryInstruction, Width.bytes, imm_truncate, reg_index]
  case h_18 => apply Or.inr; apply Or.inr; simp [memoryInstruction, Width.bytes, imm_truncate, reg_index]
  case h_20 imm => exact Or.inr (Or.inl (congrArg (fun v : BitVec 21 => some (instruction.Make_instruction_J (instruction_J.JAL (v, .Regidx 0)))) (imm_truncate imm (by decide))))
  case h_21 => exact Or.inr (Or.inl rfl)
  all_goals apply Or.inl; simp [arithmeticInstruction, reg_index, imm_truncate, upper_truncate]

/-- The projection of a compressed AST uses the upstream execution expansion. -/
theorem executes_expanded {i base : instruction} (h : expanded i = some (.ExecuteAs base)) :
    executeSupported i = pure (.ExecuteAs base) := by
  unfold expanded at h
  split at h <;> cases h <;> rfl

end Crypto.RISCV64.SailPort
