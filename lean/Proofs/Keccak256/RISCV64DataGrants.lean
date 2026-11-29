import Proofs.Keccak256.RISCV64Policy

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr Access CPU Width Instruction)
open Crypto.ARM64.Imported (allPerm_true_iff)

def Op.dataOperands (op : Op) (s : CPU) : List Access :=
  match op with
  | .core (.scalar i) => i.op.accesses s
  | _ => []

theorem Op.observes_fetch_and_data (op : Op) (cpu : CPU) :
    op.observations cpu = .fetch cpu.pc op.width :: op.dataOperands cpu := by
  cases op with
  | xorImmediate => rfl
  | core inst => cases inst <;> rfl

def dataTrace : List Op → CPU → List Access
  | [], _ => []
  | op :: rest, cpu => op.dataOperands cpu ++ dataTrace rest (op.step cpu)

theorem dataTrace_append (a b : List Op) (cpu : CPU) :
    dataTrace (a ++ b) cpu = dataTrace a cpu ++ dataTrace b (runRoundCode a cpu) := by
  induction a generalizing cpu with
  | nil => rfl
  | cons op tail ih =>
    change op.dataOperands cpu ++ dataTrace (tail ++ b) (op.step cpu) = _
    rw [ih]
    exact (List.append_assoc _ _ _).symm

set_option maxRecDepth 32768 in
set_option maxHeartbeats 28000000 in
theorem mapped_instruction_widths :
    (decoded.map fun sites => sites.all fun (off, op) =>
      decide (off % 2 = 0 ∧ off + op.width ≤ codeBytes)).getD false = true := by
  decide +kernel

theorem decoded_extent {off : Nat} {op : Op} (known : decodeAt off = some op) :
    off % 2 = 0 ∧ off + op.width ≤ codeBytes := by
  unfold decodeAt instructionAt at known
  obtain ⟨sites, parsed, selecting⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨site, selected, opEq⟩ := Option.bind_eq_some_iff.mp selecting
  have checked := mapped_instruction_widths
  rw [parsed] at checked
  have valid := List.all_eq_true.mp checked site (List.mem_of_find?_eq_some selected)
  have offset : site.1 = off := by simpa using List.find?_some selected
  have instruction : site.2 = op := Option.some.inj opEq
  obtain ⟨whereAt, code⟩ := site
  change whereAt = off at offset
  change code = op at instruction
  subst whereAt
  subst code
  exact of_decide_eq_true valid

theorem fetch_granted {base pc : Addr} {cpu : CPU} {offset : Nat} {op : Op}
    (atCode : pc = base + BitVec.ofNat 64 offset) (decoded : decodeAt offset = some op)
    (aligned : base.toNat % 2 = 0) (executable : cpu.mem.canExec base codeBytes = true) :
    allowed cpu (.fetch pc op.width) = true := by
  obtain ⟨even, width⟩ := decoded_extent decoded
  have bound : offset < 2^64 := by
    have small : codeBytes < 2^64 := by decide
    omega
  have alignment : pc.toNat % 2 = 0 := by
    rw [atCode, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
    omega
  have exec : cpu.mem.canExec pc op.width = true := by
    apply (allPerm_true_iff cpu.mem (·.x) pc op.width).mpr
    intro k inside
    rw [atCode, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff cpu.mem (·.x) base codeBytes).mp executable _ (by omega)
  simp [allowed, Access.permitted, alignment, exec]

/-- Fetch permissions come from the loaded code mapping and its recorded
instruction boundaries. Only the data operands remain in the stage proof. -/
theorem AddressPath.granted {base : Addr} {cpu initial : CPU} {code : List Op}
    (path : AddressPath base cpu code) (imageAlignment : base.toNat % 2 = 0)
    (executable : initial.mem.canExec base codeBytes = true)
    (data : (dataTrace code cpu).all (allowed initial) = true) :
    (observations code cpu).all (allowed initial) = true := by
  induction path with
  | nil => rfl
  | @step s offset op tail atPC _ decoded _ ih =>
    simp only [dataTrace, List.all_append, Bool.and_eq_true] at data
    simp only [observations, Op.observes_fetch_and_data, List.cons_append, List.all_cons,
      List.all_append, Bool.and_eq_true]
    exact ⟨fetch_granted atPC decoded imageAlignment executable, data.1, ih data.2⟩

end Crypto.Keccak256.RISCV64
