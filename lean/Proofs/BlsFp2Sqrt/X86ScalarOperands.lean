import Proofs.BlsFp2Sqrt.X86Context

namespace Crypto.BlsFp2Sqrt.X86_64

open Crypto.Baseline
open X86
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFpMul.X86_64 (Readable)

def scalarSites (i : Site) : Prop := (site i).routine = .multiply ∨ (site i).routine = .addition

def destination (i : Site) : Fin 4 :=
  match (site i).firstArg with
  | .work j => j
  | _ => 0

def rightPointer (i : Site) : Pointer := (site i).thirdArg.getD (.work 0)

def rightArea (base : Val) (s : Cpu) (i : Site) : Region :=
  if (site i).half then halfArea base else operandArea base s (rightPointer i)

theorem destination_exact (i : Site) (kind : scalarSites i) : (site i).firstArg = .work (destination i) := by
  fin_cases i <;> rfl

theorem right_present (i : Site) (kind : scalarSites i) (ordinary : (site i).half = false) :
    (site i).thirdArg = some (rightPointer i) := by
  fin_cases i <;> first | rfl | exact False.elim (by simpa [scalarSites, site, sites] using kind) | cases ordinary

structure ScalarAt {base : Val} (c : Invocation base) (i : Site) (s : Cpu) : Prop where
  dst : s.regs.get .rdi = (slot c.cpu (destination i)).base
  lhs : s.regs.get .rsi = (operandArea base c.cpu (site i).secondArg).base
  rhs : s.regs.get .rdx = (rightArea base c.cpu i).base

theorem scalar_at {base : Val} {c : Invocation base} {s t : Cpu} {i : Site} (entered : Entered c i s t)
    (kind : scalarSites i) : ScalarAt c i t := by
  refine ⟨?_, entered.arg1, ?_⟩
  · have wrote := entered.arg0
    rw [destination_exact i kind] at wrote
    exact wrote
  · unfold rightArea
    cases h : (site i).half
    · simp only [h, Bool.false_eq_true, if_false]
      exact entered.arg2 _ (right_present i kind h)
    · simp only [h, if_true]
      exact entered.half h

theorem coefficient_valid {base : Val} (c : Invocation base) (i : Fin 2) : (coefficient c.cpu i).Valid :=
  regionSlice_valid _ _ _ c.input.extent (by have := i.isLt; change 48 * Fin.val i + 48 ≤ 96; omega)

theorem coefficient_inside {base : Val} (c : Invocation base) (i : Fin 2) (p : Val)
    (h : (coefficient c.cpu i).Contains p) : (inputArea c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.input.extent (by have := i.isLt; change 48 * Fin.val i + 48 ≤ 96; omega) p h

theorem operand_readable {base : Val} (c : Invocation base) (ptr : Pointer) :
    Readable (operandArea base c.cpu ptr) c.authority := by
  cases ptr with
  | input i => exact ⟨coefficient_valid c i, fun p h => c.input.read p (coefficient_inside c i p h)⟩
  | work i => exact ⟨slot_valid c i, fun p h => c.stackRead p (slot_inside c i p h)⟩
  | sqrtExponent => exact c.exponent

theorem scalar_right_readable {base : Val} (c : Invocation base) (i : Site) :
    Readable (rightArea base c.cpu i) c.authority := by
  unfold rightArea
  split
  · exact c.half
  · exact operand_readable c _

end Crypto.BlsFp2Sqrt.X86_64
