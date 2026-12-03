import Models.RISCV64SailDecode
import Models.RISCV64SailBoard
import Proofs.RISCV64.Execution

namespace Crypto.RISCV64.SailPort

/-- The instruction starts obtained by walking the linked SHA-256 image. -/
def shaStarts := shaInstructionStarts.getD []

def offsetAfter (off : Nat) (delta : Addr) := (BitVec.ofNat 64 off + delta).toNat

def possibleOffsets (off : Nat) (i : Instruction) : List Nat :=
  let fall := offsetAfter off (BitVec.ofNat 64 i.bytes)
  match i.op with
  | .branch _ _ _ imm => [fall, offsetAfter off imm]
  | .jump imm => [offsetAfter off imm]
  | .ret => []
  | _ => [fall]

/-- Check immediate round-trips and halfword alignment of control-flow operands. -/
def validOperands : Op → Bool
  | .addi _ _ v | .andi _ _ v | .load _ _ _ v | .store _ _ _ v =>
    (v.setWidth 12).signExtend 64 == v
  | .auipc _ v => ((v.extractLsb' 12 20 ++ 0#12).signExtend 64) == v
  | .branch _ _ _ v => ((v.setWidth 13).signExtend 64 == v) && v.toNat % 2 == 0
  | .jump v => ((v.setWidth 21).signExtend 64 == v) && v.toNat % 2 == 0
  | _ => true

def validSite (starts : List Nat) (off : Nat) : Bool :=
  match decodeAt off with
  | none => false
  | some i => validOperands i.op && (possibleOffsets off i).all (fun dst => starts.contains dst)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
theorem shaControlFlow : shaStarts.all (validSite shaStarts) = true := by decide +kernel

theorem sha_entry_boundary : 0 ∈ shaStarts := by decide +kernel

theorem sha_site {off : Nat} {i : Instruction} (start : off ∈ shaStarts)
    (decoded : decodeAt off = some i) :
    validOperands i.op = true ∧ ∀ dst ∈ possibleOffsets off i, dst ∈ shaStarts := by
  have h := List.all_eq_true.mp shaControlFlow off start
  simpa [validSite, decoded, List.all_eq_true] using h

theorem step_offset {base : Addr} {s : CPU} {i : Instruction} (continues : i.op ≠ .ret) :
    ((i.step s).pc - base).toNat ∈ possibleOffsets (s.pc - base).toNat i := by
  have plus (d : Addr) : (s.pc + d - base).toNat = offsetAfter (s.pc - base).toNat d := by
    simp only [offsetAfter, BitVec.ofNat_toNat]
    congr 1
    simp only [BitVec.sub_eq_add_neg]
    ac_rfl
  rcases i with ⟨op,bytes⟩
  cases op
  case ret => exact False.elim (continues rfl)
  case branch =>
    simp only [Instruction.step, possibleOffsets, List.mem_cons, List.not_mem_nil, or_false]
    split
    · exact Or.inr (plus _)
    · exact Or.inl (plus _)
  all_goals simp only [Instruction.step, possibleOffsets, pc_put, pc_write, pc_advance,
    List.mem_singleton, plus]

theorem evenAddress_add {pc disp : Addr} (hp : pc.toNat % 2 = 0) (hd : disp.toNat % 2 = 0) :
    Sail.BitVec.access (pc + disp) 0 = 0#1 := by
  apply halfwordAddress
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, hp, hd]

end Crypto.RISCV64.SailPort
