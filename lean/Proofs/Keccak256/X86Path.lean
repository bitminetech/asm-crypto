import Proofs.Keccak256.X86Execution

namespace Crypto.Keccak256.X86_64

open X86

def sequential : Op → Bool
  | .mov .. | .lea .. | .push .q (.reg ..) | .pop .q (.reg ..) => true
  | .bin .add .. | .bin .sub .. | .bin .xor .. | .bin .and .. | .bin .cmp .. => true
  | .un .inc .. | .un .dec .. | .un .not .. | .rot .rol .. => true
  | _ => false

theorem fault_sticks (i : Instr) (cpu : Cpu) (failed : cpu.ms ≠ none) : X86.step i cpu = cpu := by
  have stopped : cpu.stopped = true := by
    cases h : cpu.ms <;> simp_all [Cpu.stopped]
  simp [X86.step, stopped]

theorem step_live_before (i : Instr) (cpu : Cpu) (executed : (X86.step i cpu).ms = none) : cpu.ms = none := by
  by_contra failed
  rw [fault_sticks _ _ failed] at executed
  exact failed executed

theorem run_live_before (code : List Instr) (cpu : Cpu) (result : (runRoundCode code cpu).ms = none) :
    cpu.ms = none := by
  induction code generalizing cpu with
  | nil => exact result
  | cons i tail ih =>
    exact step_live_before i cpu (ih _ result)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5200000 in
set_option linter.unusedSimpArgs false in
theorem sequential_pc (instruction : Instr) (cpu : Cpu)
    (linear : sequential instruction.op = true) (success : (X86.step instruction cpu).ms = none) :
    (X86.step instruction cpu).rip = cpu.rip + BitVec.ofNat 64 instruction.len := by
  have live := step_live_before instruction cpu success
  rcases instruction with ⟨op, len⟩
  cases op <;> simp only [sequential, Bool.false_eq_true] at linear
  all_goals try cases ‹BinKind› <;> simp only [sequential, Bool.false_eq_true] at linear
  all_goals try cases ‹UnKind› <;> simp only [sequential, Bool.false_eq_true] at linear
  all_goals try cases ‹RotKind› <;> simp only [sequential, Bool.false_eq_true] at linear
  all_goals try (cases ‹Size› <;> cases ‹Operand› <;> simp only [sequential, Bool.false_eq_true] at linear)
  all_goals
    simp only [Instr.op, Instr.len, X86.step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
      Bool.not_false, Bool.and_true] at success ⊢
  all_goals repeat' split
  all_goals repeat' split at success
  all_goals simp_all [Cpu.setRip, Cpu.halt]

inductive AddressPath (base : Val) : Cpu → List Instr → Prop where
  | nil (cpu : Cpu) : AddressPath base cpu []
  | step {cpu : Cpu} {offset : Nat} {i : Instr} {tail : List Instr}
      (atPC : cpu.rip = base + BitVec.ofNat 64 offset) (fits : offset < 2^64)
      (atCode : decodeAt offset = some i) (rest : AddressPath base (X86.step i cpu) tail) :
      AddressPath base cpu (i :: tail)

theorem AddressPath.append {base : Val} {cpu : Cpu} {first second : List Instr}
    (beginning : AddressPath base cpu first) (later : AddressPath base (runRoundCode first cpu) second) :
    AddressPath base cpu (first ++ second) := by
  induction beginning with
  | nil => exact later
  | step pc fits decoded _ ih => exact .step pc fits decoded (ih later)

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | offset, i :: rest => (decide (decodeAt offset = some i ∧ offset < 2^64) &&
      (rest.isEmpty || sequential i.op)) && checkFragment (offset + i.len) rest

set_option maxRecDepth 8192 in
theorem fragment_path {base : Val} {cpu : Cpu} {code : List Instr} {offset : Nat}
    (verified : checkFragment offset code = true) (pc : cpu.rip = base + BitVec.ofNat 64 offset)
    (complete : (runRoundCode code cpu).ms = none) : AddressPath base cpu code := by
  induction code generalizing cpu offset with
  | nil => exact .nil _
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at verified
    have first := verified.1.1
    refine .step pc first.2 first.1 ?_
    cases tail with
    | nil => exact .nil _
    | cons next tail =>
      have selected : sequential i.op = true := verified.1.2
      have live := run_live_before (next :: tail) (X86.step i cpu) complete
      have address := sequential_pc i cpu selected live
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at address
      exact ih verified.2 address complete

end Crypto.Keccak256.X86_64
