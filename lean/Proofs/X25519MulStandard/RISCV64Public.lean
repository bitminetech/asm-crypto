import Proofs.X25519MulStandard.RISCV64Native
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.Poly1305.RISCV64 (Op Replay execute PublicFlow publicPath public_path observations)

def publicRegisters : List Reg := [2,10,11,12,1]

abbrev SamePublic (s t : CPU) : Prop := PublicFlow publicRegisters s t

def bodyBeforeReturn : List Op := entry ++ body ++ [scalar (.addi 2 2 64) 2, clear 10]

theorem program_body : program = bodyBeforeReturn ++ [scalar .ret 2] := by
  simp only [program, bodyBeforeReturn, body, exit, List.append_assoc]
  rfl

set_option maxRecDepth 32768 in
theorem checked_public : (publicPath bodyBeforeReturn publicRegisters).isSome = true := by
  decide +kernel

private theorem observations_append (front back : List Op) (s : CPU) :
    observations (front ++ back) s = observations front s ++ observations back (execute front s) := by
  induction front generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [List.cons_append, observations, ih, execute, List.foldl_cons]

theorem public_trace {base : Addr} {s t outS outT : CPU} {a b : List (List Access)}
    (first : Replay instructions base s program a outS)
    (second : Replay instructions base t program b outT) (same : SamePublic s t) : a = b := by
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp checked_public
  obtain ⟨head, after⟩ := public_path flow same
  have tail (x : CPU) : observations [scalar .ret 2] x = [[Access.fetch x.pc 2]] := rfl
  rw [first.observations_eq, second.observations_eq, program_body,
    observations_append, observations_append, head, tail, tail, after.pc]

def localClobbers : List Reg := [5,6,7,10,11,13,14,15,16,17,28,29,30,31]

private theorem untouched_except_stack (ops : List Op) (s : CPU) (r : Reg)
    (safe : ops.all (fun op => decide (op.target ≠ some r)) = true) :
    (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    exact (ih (op.step s) safe.2).trans (op.keeps_register s r (of_decide_eq_true safe.1))

set_option maxRecDepth 32768 in
theorem native_registers (s : CPU) (r : Reg) (held : r ∉ localClobbers) :
    (execute program s).reg r = s.reg r := by
  by_cases stack : r = 2#5
  · subst r
    exact (serial_effect s).stack
  · have check : ∀ r : Reg, r ∉ localClobbers → r ≠ 2#5 →
        program.all (fun op => decide (op.target ≠ some r)) = true := by decide +kernel
    exact untouched_except_stack program s r (check r held stack)

end Crypto.X25519.Mul.Standard.RISCV64
