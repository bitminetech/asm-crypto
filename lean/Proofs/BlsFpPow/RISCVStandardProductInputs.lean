import Proofs.BlsFpPow.RISCVStandardWindows
import Proofs.BlsFpMul.RISCVStandardFrame
import Proofs.BlsFpMul.RISCVStandardGrants

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Memory Access reg_put)
open Crypto.BlsFpMul.RISCV64.StandardCall (Footprints CallGrants resultRegion leftRegion rightRegion constantRegion)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)

structure Working {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  stack : s.reg 2#5 = localBase c.cpu
  perms : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  reads : ∀ p n, c.cpu.mem.canRead p n = true → s.mem.canRead p n = true
  external : ∀ p, ¬(fullStack c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p

structure ProductOperands {base : Addr} (c : Invocation base) (site : Site) (s : CPU) (dst lhs rhs : Slot) : Prop where
  working : Working c s
  dest : s.reg 12#5 = (slot c.cpu dst).base
  left : s.reg 10#5 = (slot c.cpu lhs).base
  right : s.reg 11#5 = (slot c.cpu rhs).base
  destLeft : dst ≠ lhs
  destRight : dst ≠ rhs

private theorem updated_reg (s : CPU) (target link : Addr) (r : Crypto.RISCV64.Reg)
    (other : r ≠ 1#5) :
    ({ s.put 1#5 link with pc := target } : CPU).reg r = s.reg r := by
  change (s.put 1#5 link).reg r = _
  by_cases zero : r = (0 : Crypto.RISCV64.Reg)
  · subst r
    rfl
  · rw [reg_put, if_neg zero, if_neg other]

theorem callee_reg (base : Addr) (site : Site) (s : CPU) (r : Crypto.RISCV64.Reg)
    (other : r ≠ 1#5) :
    (entryState base site s).reg r = s.reg r :=
  updated_reg s (calleeBase base) (returnAddress base site) r other

set_option maxRecDepth 12000 in
theorem child_geometry {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {d x y : Slot}
    (args : ProductOperands c site s d x y) :
    let child := entryState base site s
    stackRegion child = childStack c.cpu ∧ resultRegion child = slot c.cpu d ∧
      leftRegion child = slot c.cpu x ∧ rightRegion child = slot c.cpu y ∧ constantRegion child = poolArea base := by
  let child := entryState base site s
  have stack := (callee_reg base site s 2#5 (by decide)).trans args.working.stack
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · change Region.mk (child.reg 2#5 - 80#64) 80 = _
    rw [stack, localBase, BitVec.sub_sub]
    simp [childStack, Crypto.HMACSHA256.regionSlice, fullStack, Crypto.HMACSHA256.stackRegion]
  · change Region.mk (child.reg 12#5) 48 = _
    rw [callee_reg _ _ _ _ (by decide), args.dest]
    rfl
  · change Region.mk (child.reg 10#5) 48 = _
    rw [callee_reg _ _ _ _ (by decide), args.left]
    rfl
  · change Region.mk (child.reg 11#5) 48 = _
    rw [callee_reg _ _ _ _ (by decide), args.right]
    rfl

private theorem slots_disjoint {base : Addr} (c : Invocation base) (i j : Slot) (ne : i ≠ j) :
    (slot c.cpu i).Disjoint (slot c.cpu j) := by
  rcases lt_trichotomy i.val j.val with lt | eq | gt
  · exact slot_separate c i j lt
  · exact False.elim (ne (Fin.ext eq))
  · exact fun p h => slot_separate c j i gt p ⟨h.2, h.1⟩

private theorem scratch_separated {base : Addr} (c : Invocation base) (i : Slot) :
    (childStack c.cpu).Disjoint (slot c.cpu i) :=
  regionSlices_disjoint _ _ _ _ _ c.stack_valid (by omega)
    (by change 80 + 48 * i.val + 48 ≤ 1008; have := i.isLt; omega)

theorem child_footprints {base : Addr} (c : Invocation base) (site : Site) {s : CPU} {d x y : Slot}
    (args : ProductOperands c site s d x y) : Footprints (entryState base site s) := by
  obtain ⟨stack, result, left, right, pool⟩ := child_geometry c site args
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stack]
    exact regionSlice_valid _ _ _ c.stack_valid (by change 80 ≤ 1008; decide)
  · rw [result]; exact slot_valid c d
  · rw [left]; exact slot_valid c x
  · rw [right]; exact slot_valid c y
  · rw [pool]; exact c.pool.extent
  · rw [stack, result]; exact scratch_separated c d
  · rw [stack, left]; exact scratch_separated c x
  · rw [stack, right]; exact scratch_separated c y
  · rw [stack, pool]
    exact fun p h => c.stackPool p
      ⟨regionSlice_inside _ _ _ c.stack_valid (by change 80 ≤ 1008; decide) _ h.1, h.2⟩
  · rw [result, left]; exact slots_disjoint c d x args.destLeft
  · rw [result, right]; exact slots_disjoint c d y args.destRight

end Crypto.BlsFpPow.RISCV64.Standard
