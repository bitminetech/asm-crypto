import Proofs.BlsFp2Sqrt.RISCVScalarRun

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFp2Square.RISCV64 (ReadWindow WriteWindow)

def scalarSites (i : Site) : Prop := (site i).routine = .multiply ∨ (site i).routine = .addition

def destination (i : Site) : Fin 4 :=
  match (site i).firstArg with
  | .work j => j
  | _ => 0

def rightPointer (i : Site) : Pointer := (site i).thirdArg.getD (.work 0)

def rightArea (base : Addr) (s : CPU) (i : Site) : Region :=
  if (site i).half then halfArea base else operandArea base s (rightPointer i)

theorem destination_exact (i : Site) (kind : scalarSites i) : (site i).firstArg = .work (destination i) := by
  fin_cases i <;> rfl

theorem right_present (i : Site) (kind : scalarSites i) (ordinary : (site i).half = false) :
    (site i).thirdArg = some (rightPointer i) := by
  fin_cases i <;> first | rfl | exact False.elim (by simpa [scalarSites, site, sites] using kind) | cases ordinary

structure ScalarAt {base : Addr} (c : Invocation base) (i : Site) (s : CPU) : Prop where
  dst : s.reg 10 = (slot c.cpu (destination i)).base
  lhs : s.reg 11 = (operandArea base c.cpu (site i).secondArg).base
  rhs : s.reg 12 = (rightArea base c.cpu i).base

theorem scalar_at {base : Addr} {c : Invocation base} {s t : CPU} {i : Site} (entered : Entered c i s t)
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

theorem right_window {base : Addr} (c : Invocation base) (i : Site) : Window (rightArea base c.cpu i) := by
  unfold rightArea
  split
  · exact c.half
  · exact operand_window c (rightPointer i)

theorem operand_read {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (ptr : Pointer)
    (p : Addr) (h : (operandArea base c.cpu ptr).Contains p) : s.mem.canRead p 1 = true := by
  apply ctx.canRead
  cases ptr with
  | input i => exact c.readInput p (coefficient_inside c i h)
  | work i => exact c.readStack p (slot_inside c i h)
  | sqrtExponent => exact c.readConstants p (.inl h)

theorem right_read {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (i : Site)
    (p : Addr) (h : (rightArea base c.cpu i).Contains p) : s.mem.canRead p 1 = true := by
  unfold rightArea at h
  split at h
  · exact ctx.canRead p (c.readConstants p (.inr (.inl h)))
  · exact operand_read ctx (rightPointer i) p h

theorem operand_separate {base : Addr} (c : Invocation base) (ptr : Pointer) :
    (childFrame c.cpu).Disjoint (operandArea base c.cpu ptr) := by
  cases ptr with
  | input lane =>
    exact fun p h => c.stackInput p ⟨child_inside c p h.1, coefficient_inside c lane h.2⟩
  | work lane => exact child_disjoint_slot c lane
  | sqrtExponent =>
    exact fun p h => c.separated p (.inl (child_inside c p h.1)) (.inr (.inl (.inl h.2)))

theorem operand_alias {base : Addr} (c : Invocation base) (i : Fin 4) (ptr : Pointer) :
    (slot c.cpu i).base = (operandArea base c.cpu ptr).base ∨
      (slot c.cpu i).Disjoint (operandArea base c.cpu ptr) := by
  cases ptr with
  | input lane =>
    exact .inr (fun p h => c.stackInput p ⟨slot_inside c i h.1, coefficient_inside c lane h.2⟩)
  | work lane =>
    by_cases equal : i = lane
    · exact .inl (congrArg (fun n => (slot c.cpu n).base) equal)
    · exact .inr (distinct_slots c equal)
  | sqrtExponent =>
    exact .inr (fun p h => c.separated p (.inl (slot_inside c i h.1)) (.inr (.inl (.inl h.2))))

end Crypto.BlsFp2Sqrt.RISCV64
