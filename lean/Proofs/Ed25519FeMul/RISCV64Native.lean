import Proofs.Ed25519FeMul.RISCV64Serial
import Proofs.X25519Mul.RISCV64Native

namespace Crypto.Ed25519.FeMul.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (Op DataGrants CodeGrants Replay execute loaded checkFragment fragment_replay dataGrants_append)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.X25519.Mul.RISCV64 (exit grants_of_windows)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem path_checked : checkFragment instructions 0 program = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem program_grants (s : CPU) (g : Crypto.X25519.Mul.RISCV64.Grants (execute argumentPermutation s)) :
    DataGrants program s := by
  have old := Crypto.X25519.Mul.RISCV64.program_grants (execute argumentPermutation s) g
  have old_code : Crypto.X25519.Mul.RISCV64.program =
      [scalar (.addi 2 2 (-64)) 2] ++ sharedBody ++ exit := by rfl
  rw [old_code] at old
  simp only [List.append_assoc, dataGrants_append, execute_append] at old
  have commute := reserve_permutation s
  simp only [execute_append] at commute
  have code : program = [scalar (.addi 2 2 (-64)) 2] ++ argumentPermutation ++
      sharedBody ++ [scalar (.addi 10 0 0) 2] ++ exit := by rfl
  rw [code]
  simp only [List.append_assoc, dataGrants_append, execute_append]
  refine ⟨grants_of_windows _ _ [] (by decide) (by simp),
    grants_of_windows _ _ [] (by decide) (by simp), ?_,
    grants_of_windows _ _ [] (by decide) (by simp),
    grants_of_windows _ _ [] (by decide) (by simp)⟩
  rw [commute]
  exact old.2.1

theorem native_trace {base : Addr} (s : CPU) (pc : s.pc = base)
    (code : loaded instructions base s) (codeRights : CodeGrants instructions base s)
    (rights : Crypto.X25519.Mul.RISCV64.Grants (execute argumentPermutation s)) :
    ∃ trace, Replay instructions base s program trace (execute program s) :=
  fragment_replay path_checked (by simpa using pc) code codeRights (program_grants s rights)

end Crypto.Ed25519.FeMul.RISCV64
