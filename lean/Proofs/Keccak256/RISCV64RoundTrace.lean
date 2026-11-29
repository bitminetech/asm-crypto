import Proofs.Keccak256.RISCV64Execution
import Proofs.Keccak256.RISCV64Permutation

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr Access CPU Instruction)
open EthLib.Cryptography.Hash.Keccak (ROUNDS RC)

def observations : List Op → CPU → List Access
  | [], _ => []
  | op :: rest, cpu => op.observations cpu ++ observations rest (op.step cpu)

theorem observations_append (first second : List Op) (cpu : CPU) :
    observations (first ++ second) cpu =
      observations first cpu ++ observations second (runRoundCode first cpu) := by
  induction first generalizing cpu with
  | nil => rfl
  | cons op rest ih =>
    change op.observations cpu ++ observations (rest ++ second) (op.step cpu) = _
    rw [ih]
    exact (List.append_assoc _ _ _).symm

theorem Execution.events {base : Addr} {cpu out : CPU} {code : List Op} {events : List Access}
    (path : Execution base cpu code events out) : events = observations code cpu := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => simp only [observations, ih]

/-- The round's instruction fetches and operands depend on the instruction
address, stack pointer and round-constant pointer. -/
theorem round_accesses {op : Op} {command : Assignment} (recognized : roundInstruction op = some command)
    {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) (table : s.reg 17#5 = t.reg 17#5) :
    op.observations s = op.observations t := by
  cases op with
  | xorImmediate => simp [Op.observations, pc]
  | core inst =>
    cases inst with
    | sub | lui | jal => simp [roundInstruction] at recognized
    | scalar instruction =>
      rcases instruction with ⟨operation, width⟩
      cases operation with
      | load size dst base offset =>
        cases size <;> try (simp [roundInstruction] at recognized)
        by_cases atStack : base = 2#5
        · subst base
          simp [Op.observations, Instruction.observations, Crypto.RISCV64.Op.accesses, pc, stack]
        · by_cases atTable : base = 17#5 ∧ offset = 0#64
          · rcases atTable with ⟨rfl, rfl⟩
            simp [Op.observations, Instruction.observations, Crypto.RISCV64.Op.accesses, pc, table]
          · simp [roundInstruction, atStack, atTable] at recognized
      | store size src base offset =>
        cases size <;> try (simp [roundInstruction] at recognized)
        by_cases atStack : base = 2#5
        · subst base
          simp [Op.observations, Instruction.observations, Crypto.RISCV64.Op.accesses, pc, stack]
        · simp [roundInstruction, atStack] at recognized
      | _ => simp [Op.observations, Instruction.observations, Crypto.RISCV64.Op.accesses, pc]

set_option maxRecDepth 8192 in
theorem round_code_public {code : List Op} {commands : List Assignment}
    (inspected : code.mapM roundInstruction = some commands) (pointers : commands.all keepsRoundPointers = true)
    (linear : code.all Op.linear = true) {s t : CPU} {frame table : Addr} {constant : UInt64}
    (left : RoundTable s frame table constant) (right : RoundTable t frame table constant)
    (pc : s.pc = t.pc) :
    observations code s = observations code t := by
  induction code generalizing commands s t with
  | nil => rfl
  | cons op tail ih =>
    cases first : roundInstruction op with
    | none => simp [List.mapM_cons, first] at inspected
    | some command =>
      cases remaining : tail.mapM roundInstruction with
      | none => simp [List.mapM_cons, first, remaining] at inspected
      | some rest =>
        have shape : command :: rest = commands := by
          simpa [List.mapM_cons, first, remaining, pure] using inspected
        subst commands
        simp only [List.all_cons, Bool.and_eq_true] at pointers linear
        have stack := left.stack.trans right.stack.symm
        have atTable := left.pointerAt.trans right.pointerAt.symm
        have next : (op.step s).pc = (op.step t).pc := by
          rw [op.linear_pc linear.1 s, op.linear_pc linear.1 t, pc]
        simp only [observations, round_accesses first pc stack atTable,
          ih remaining pointers.2 linear.2 (left.after_instruction first pointers.1)
            (right.after_instruction first pointers.1) next]

set_option maxRecDepth 8192 in
theorem native_round_public {code : List Op} (identified : roundCode = some code)
    {s t : CPU} {frame table : Addr} (i : Fin ROUNDS) (left : RoundTable s frame table RC[i])
    (right : RoundTable t frame table RC[i]) (pc : s.pc = t.pc) :
    observations code s = observations code t := by
  obtain ⟨commands, inspected, _⟩ := round_computes (readWord frame s) i
  have pointers := checkedRoundPointers
  rw [inspected] at pointers
  have linear := round_span
  rw [identified] at linear
  have actual : code.mapM roundInstruction = some commands := by
    simpa [roundProgram, identified] using inspected
  exact round_code_public actual pointers (congrArg Prod.fst linear) left right pc

end Crypto.Keccak256.RISCV64
