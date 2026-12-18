import Proofs.BlsSimpleSwu.RISCVAddAdmission
import Proofs.BlsFp2Inverse.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2500000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp2Inverse (inputArea outputArea)
open Crypto.BlsFp2Inverse.RISCV64 renaming layout → invLayout, frame → invFrame
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.RISCV64.SailPort (RAMWindow)

inductive Inversion where
  | invZA | invA | invDen

def Inversion.site : Inversion → CallSite
  | .invZA => .invZA
  | .invA => .invA
  | .invDen => .invDen

def Inversion.lhs : Inversion → Operand
  | .invZA => .work 7
  | .invA => .coeff 0
  | .invDen => .work 3

def Inversion.target : Inversion → Fin 9
  | .invZA => 8
  | .invA => 7
  | .invDen => 7


theorem Inversion.separate (op : Inversion) : Operand.work op.target ≠ op.lhs := by
  cases op <;> decide

variable {base : Addr} {s : CPU} {op : Inversion}

structure InverseReady (base : Addr) (origin current : CPU) (op : Inversion) : Prop extends
    LocalState base origin current op.site.start where
  canonical : reduced (read (layout origin) current.mem op.lhs)

structure InverseGeometry (base : Addr) (origin e : CPU) (op : Inversion) : Prop where
  src : inputArea (invLayout e) = op.lhs.region (layout origin)
  dst : outputArea (invLayout e) = (Operand.work op.target).region (layout origin)
  scratch : invFrame e = childArea origin 1248

theorem inverse_geometry {origin : CPU} (p : InverseReady base origin s op) :
    InverseGeometry base origin (entered op.site base s) op := by
  have call := entered_effect op.site base s
  constructor
  · change (⟨(entered op.site base s).reg 10#5, 96⟩ : Region) = _
    rw [call.first]
    cases op <;> simp [Inversion.site, Inversion.lhs, CallSite.first, p.cursor.stack, p.cursor.table,
      Operand.region, layout, Layout.tableArea, Layout.workArea, HMACSHA256.regionSlice]
  · change (⟨(entered op.site base s).reg 11#5, 96⟩ : Region) = _
    rw [call.second]
    cases op <;> simp [Inversion.site, Inversion.target, CallSite.second, p.cursor.stack,
      Operand.region, layout, Layout.workArea, HMACSHA256.regionSlice]
  · change Region.mk ((entered op.site base s).reg 2#5 - 1248#64) 1248 = _
    rw [call.stack, p.cursor.stack, ← child_base origin _ (by decide : 1248 ≤ 1552)]
    rfl

theorem operand_ram (c : Invocation base) (a : Operand) : Window (a.region (layout c.cpu)) := by
  refine ⟨a.valid (layout_valid c.toResources), operand_aligned c a, ?_⟩
  cases a with
  | input => exact c.inputWindow.ram
  | coeff i =>
    exact (c.literals .table).ram.offset (k := 96 * i.val) (size := 96)
      (by change 96 * i.val + 96 ≤ 288; omega) (by decide)
  | work i =>
    have work : RAMWindow (workArea c.cpu).base 880 :=
      c.stackRAM.offset (k := 1552) (size := 880) (by decide) (by decide)
    rw [work_base] at work
    exact work.offset (k := 96 * i.val) (size := 96) (by omega) (by decide)

theorem child_ram (c : Invocation base) (n : Nat) (fit : n ≤ 1552) (pos : 0 < n) :
    RAMWindow (childArea c.cpu n).base n :=
  c.stackRAM.offset (k := 1552 - n) (size := n) (by omega) pos

theorem inverse_constants (c : Invocation base) {p : Addr}
    (inside : BlsFp2Inverse.RISCV64.constants (inverseAt base) p) :
    ∃ k, (literalArea c.cpu k).Contains p := by
  have eq : inverseAt base = inverseAt c.cpu.pc := by rw [c.pc]
  rw [eq] at inside
  rcases inside with a | a | a | a | a
  · exact ⟨.invExponent, a⟩
  · exact ⟨.invOne, a⟩
  · exact ⟨.invModulus, a⟩
  · exact ⟨.invAdd, a⟩
  · exact ⟨.invNeg, a⟩

#print axioms Inversion.separate
#print axioms inverse_geometry
#print axioms operand_ram
#print axioms child_ram
#print axioms inverse_constants

end Crypto.BlsSimpleSwu.RISCV64
