import Proofs.KzgCellIndices.X86Loop
import Proofs.Poly1305.X86Fragments
import Proofs.X86_64.PlatformFrame

namespace Crypto.KzgCellIndices.X86_64

open X86
open Crypto.Reference.KzgCellIndices
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (scalarShape)
open Crypto.X86_64 (ScalarLeaf platformState scalar_platform_frame savedReg)

private theorem scan_member (indices : List IndexBytes) {i : Instr} (inScan : i ∈ scanCode indices) :
    i ∈ code := by
  induction indices with
  | nil =>
      simp only [scanCode, finish, returnCode, Status.number, List.mem_cons, List.not_mem_nil, or_false] at inScan
      rcases inScan with rfl | rfl <;> simp [code]
  | cons index tail ih =>
      by_cases valid : indexValue index < cellsPerExtendedBlob
      · simp only [scanCode, if_pos valid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at inScan
        rcases inScan with (rfl | rfl) | (rfl | rfl | rfl) | tail
        all_goals first | exact ih tail | simp [code, compareIndex, invalidJump, advanceInput, decrement, repeatJump]
      · simp only [scanCode, if_neg valid, finish, returnCode, Status.number,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at inScan
        rcases inScan with (rfl | rfl) | (rfl | rfl)
        all_goals simp [code, compareIndex, invalidJump]

theorem invocation_member (indices : List IndexBytes) {i : Instr} (executed : i ∈ invocationCode indices) :
    i ∈ code := by
  simp only [invocationCode, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at executed
  rcases executed with (rfl | rfl) | inside
  · simp [code, emptyTest]
  · simp [code, emptyJump]
  · exact scan_member indices inside

private theorem scalar (i : Instr) (inside : i ∈ code) : ScalarLeaf i := by
  have checked : code.all (fun i => (scalarShape i.op).isSome) = true := by decide +kernel
  obtain ⟨⟨form, equal⟩, _⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp checked i inside)
  exact ⟨form, equal⟩

theorem frame_platform (ops : List Instr) (s : Cpu) (subset : ∀ i ∈ ops, i ∈ code) :
    platformState (execute ops s) = platformState s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
      exact (ih _ (fun j known => subset j (List.mem_cons_of_mem _ known))).trans
        (scalar_platform_frame i s (scalar i (subset i List.mem_cons_self)))

private theorem step_register (i : Instr) (s : Cpu) (inside : i ∈ code)
    (r : GPR) (rax : r ≠ .rax) (rdi : r ≠ .rdi) (rsi : r ≠ .rsi) (rsp : r ≠ .rsp) :
    (step i s).regs.get r = s.regs.get r := by
  simp only [code, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [X86.step, Cpu.halt, Cpu.setRip, Cpu.setFlags, Cpu.setReg,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, wellFormed2, Operand.isMem,
      Regs.get_set_ne, Ne.symm rax, Ne.symm rdi, Ne.symm rsi, Ne.symm rsp]
  all_goals
    repeat' first | split | simp_all [Cpu.halt, Cpu.setReg, Regs.get_set_ne, Ne.symm rax,
      Ne.symm rdi, Ne.symm rsi, Ne.symm rsp]

theorem frame_saved (ops : List Instr) (s : Cpu) (subset : ∀ i ∈ ops, i ∈ code) (r : Fin 6) :
    (execute ops s).regs.get (savedReg r) = s.regs.get (savedReg r) := by
  have avoid : ∀ r : Fin 6, savedReg r ≠ .rax ∧ savedReg r ≠ .rdi ∧ savedReg r ≠ .rsi ∧ savedReg r ≠ .rsp := by
    decide +kernel
  obtain ⟨rax, rdi, rsi, rsp⟩ := avoid r
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
      exact (ih _ (fun j known => subset j (List.mem_cons_of_mem _ known))).trans
        (step_register i s (subset i List.mem_cons_self) _ rax rdi rsi rsp)

end Crypto.KzgCellIndices.X86_64
