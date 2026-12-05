import Proofs.BlsFpFromBytes64.RISCVInitialPath
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (execute execute_append PublicFlow public_path publicPath)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append run_core run_append)

theorem observe_core (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    observations (ops.map .core) s = Crypto.Poly1305.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact congrArg (_ :: ·) (ih (op.step s))

def initialCode := (capture ++ loadInput ++ zeroPath).map Op.core

def operandTrace (s : CPU) : Nat → List (List Access)
  | 0 => observations (capture.map .core) s
  | n + 1 => operandTrace s n ++ observations ((loadLimb n).map .core) (operandsAfter (captured s) n)

def clearTrace (s : CPU) : Nat → List (List Access)
  | 0 => operandTrace s 8 ++ observations zeroHead (operandsAfter (captured s) 8)
  | n + 1 => clearTrace s n ++ observations zeroLoop (zeroAfter (operandsAfter (captured s) 8) n)

private theorem operand_trace_shape (s : CPU) (n : Nat) (fits : n ≤ 8) :
    observations ((capture ++ (List.range n).flatMap loadLimb).map Op.core) s = operandTrace s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← List.append_assoc, List.map_append, observations_append, ih (by omega), run_core, execute_append,
      capture_effect, load_operands _ n (by omega), operandTrace]

private theorem clear_trace_shape (s : CPU) :
    observations initialCode s = clearTrace s 4 := by
  rw [initialCode, List.map_append, observations_append]
  have operand : observations ((capture ++ loadInput).map Op.core) s = operandTrace s 8 :=
    operand_trace_shape s 8 (by decide)
  rw [operand]
  have data : Crypto.AES128CTR.RISCV64.runDecoded ((capture ++ loadInput).map Op.core) s =
      operandsAfter (captured s) 8 := by
    rw [run_core, execute_append, capture_effect]
    exact load_operands _ 8 (by decide)
  rw [data]
  simp only [zeroPath, List.map_append, observations_append, run_append, run_core, zero_setup_effect, zero_body_effect]
  simp only [clearTrace, zeroHead, zeroLoop, zeroAfter, List.append_assoc]

theorem operand_path_exact {base : Addr} (c : Invocation base) (n : Nat) (fits : n ≤ 8) :
    Path c.cpu c.cpu (operandTrace c.cpu n) (operandsAfter (captured c.cpu) n) := by
  induction n with
  | zero => exact capture_path c (original_placed c)
  | succ n ih =>
    have past := ih (by omega)
    let curr := operandsAfter (captured c.cpu) n
    have input : curr.reg 18 = (input c.cpu).base :=
      (operands_register _ _ (by omega) 18 (by decide) (by decide)).trans (captured_source c.cpu)
    have stack : curr.reg 2#5 = (localArea c.cpu).base := by
      rw [local_area_base]
      exact (operands_register _ _ (by omega) 2#5 (by decide) (by decide)).trans (captured_stack c.cpu)
    have pc : curr.pc = c.cpu.pc + BitVec.ofNat 64 (32 + 76 * n) := by
      rw [show curr.pc = _ from operands_pc _ n, BitVec.ofNat_add, ← BitVec.add_assoc]
      rfl
    rw [advance_operands, operandTrace]
    exact past.append (one_operand_path c past (past.keeps_placed (original_placed c)) ⟨n, by omega⟩ pc input stack)

theorem clear_path_exact {base : Addr} (c : Invocation base) (n : Nat) (fits : n ≤ 4) :
    Path c.cpu c.cpu (clearTrace c.cpu n) (zeroAfter (operandsAfter (captured c.cpu) 8) n) := by
  let s := operandsAfter (captured c.cpu) 8
  have pc : s.pc = c.cpu.pc + 640#64 := by
    rw [show s.pc = _ from operands_pc _ 8]
    change c.cpu.pc + 32#64 + 608#64 = _
    rw [BitVec.add_assoc]
    rfl
  have sp : s.reg 2#5 = (localArea c.cpu).base := by
    rw [local_area_base]
    exact (operands_register _ _ (by decide) 2#5 (by decide) (by decide)).trans (captured_stack c.cpu)
  induction n with
  | zero =>
    have past := operand_path_exact c 8 (by decide)
    exact past.append (zero_head_path (past.keeps_placed (original_placed c)) pc)
  | succ n ih =>
    have past := ih (by omega)
    exact past.append (zero_iteration_path c ⟨n, by omega⟩ sp pc past (past.keeps_placed (original_placed c)))

theorem initialized_path_exact {base : Addr} (c : Invocation base) :
    Path c.cpu c.cpu (observations initialCode c.cpu) (initialized c.cpu) := by
  rw [clear_trace_shape, initialized, show execute loadInput (captured c.cpu) = _ from load_operands _ 8 (by decide)]
  have exact_state (s : CPU) : execute zeroPath s = zeroAfter s 4 := by
    simp only [zeroPath, execute_append, zero_setup_effect, zero_body_effect, zeroAfter]
  rw [exact_state]
  exact clear_path_exact c 4 (by decide)

set_option maxRecDepth 20000 in
theorem initial_public {s t : CPU} (same : PublicFlow [0, 2, 11] s t) :
    observations initialCode s = observations initialCode t := by
  have checked : (publicPath (capture ++ loadInput ++ zeroPath) [0, 2, 11]).isSome = true := by decide +kernel
  obtain ⟨_, flow⟩ := Option.isSome_iff_exists.mp checked
  unfold initialCode
  rw [observe_core, observe_core]
  exact (public_path flow same).1

end Crypto.BlsFpFromBytes64.RISCV64
