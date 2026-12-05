import Proofs.BlsFp12Square.RISCVMulChild
import Proofs.BlsFp12Square.RISCVPlatform
import Proofs.BlsFp6Add.RISCVTrace
import Proofs.BlsFp6Add.RISCVReturn
import Proofs.BlsFp6Sub.RISCVTrace
import Proofs.BlsFp6Sub.RISCVReturn

namespace Crypto.BlsFp12Square.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_inside coefficient_valid value_add value_sub)
open Crypto.BlsFp6Neg (fullRegion readFp6 readFp2 coefficientRegion)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

theorem result_alias {base : Addr} (c : Invocation base) (o : Destination) (a : Operand)
    (scratch : ∀ j, o = .result j → ∃ i, a = .scratch i) :
    o.address (layout c.cpu) = a.address (layout c.cpu) ∨
      (fullRegion (o.address (layout c.cpu))).Disjoint (fullRegion (a.address (layout c.cpu))) := by
  cases o with
  | scratch i => exact operand_alias c i a
  | result j =>
    obtain ⟨i, rfl⟩ := scratch j rfl
    refine .inr (fun p h => (valid_layout c).workOut p
      ⟨Crypto.BlsFp12Square.work_inside (valid_layout c) i p h.2, coefficient_inside c.resultValid j p h.1⟩)

theorem output_write {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s) (o : Destination) :
    WriteWindow (fullRegion (o.address (layout c.cpu))) s.mem := by
  cases o with
  | scratch i => exact operand_write c ctx i
  | result j =>
    have grant := shifted_write c.grantsResult (288 * j.val) 288 (by omega)
      (by change _ ≤ 576; omega)
    exact fun off aligned fits => ctx.grants _ (grant off aligned fits)

theorem output_valid {base : Addr} (c : Invocation base) (o : Destination) :
    (fullRegion (o.address (layout c.cpu))).Valid := by
  cases o with
  | scratch i => exact work_valid (valid_layout c) i
  | result j => exact coefficient_valid c.resultValid j

theorem local_stack {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).scratch) :
    (⟨s.reg 2#5 - 224#64, 224⟩ : Region) = slice (layout c.cpu).child 1040 224 := by
  change (⟨s.reg 2#5 - 224#64, 224⟩ : Region) = ⟨c.cpu.reg 2#5 - 2240#64 + 1040#64, 224⟩
  rw [sp]
  apply congrArg (fun p => Region.mk p 224)
  change c.cpu.reg 2#5 - 976#64 - 224#64 = _
  bv_omega

theorem local_window {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).scratch) :
    (⟨s.reg 2#5 - 224#64, 224⟩ : Region) = slice (stack c.cpu) 1040 224 := by
  rw [local_stack c sp, child_slice]
  simp [slice, BitVec.add_zero]

theorem local_in_child {base : Addr} (c : Invocation base) {s : CPU}
    (sp : s.reg 2#5 = (layout c.cpu).scratch) (p : Addr)
    (hit : (⟨s.reg 2#5 - 224#64, 224⟩ : Region).Contains p) : (layout c.cpu).child.Contains p := by
  have valid : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid _ _ _ c.stackValid (by change 1264 ≤ 2240; decide) (by decide)
  exact slice_inside _ _ _ valid (by change 1040 + 224 ≤ 1264; decide) (by decide) p
    ((local_stack c sp) ▸ hit)

theorem lane_bound {m : Memory} {p : Addr} (h : (readFp6 m p).canonical) (i : Fin 3) :
    (readFp2 m (coefficientRegion p i).base).canonical := by
  obtain ⟨a, b, c⟩ := h
  fin_cases i
  · exact a
  · exact b
  · exact c

namespace Add

open Crypto.BlsFp6Add.RISCV64 (Boundary destination left right)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

theorem execute {base : Addr} (c : Invocation base) {s : CPU} (d : Destination) (a b : Operand)
    (placed : Placed c.cpu s) (ctx : Context c.cpu s)
    (go : Located c.cpu s ⟨d, .add a b⟩)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
    (scratchA : ∀ j, d = .result j → ∃ i, a = .scratch i)
    (scratchB : ∀ j, d = .result j → ∃ i, b = .scratch i) :
    Path c.cpu s (BlsFp6Add.RISCV64.observation s) (BlsFp6Add.RISCV64.fullRun s) ∧
      ChildResult c.cpu s (BlsFp6Add.RISCV64.fullRun s) ⟨d, .add a b⟩ ∧ Boundary s := by
  have addr (i : BlsFp6Add.RISCV64.Image) : i.addr s = (Image.addition i).addr c.cpu := by
    have pc : s.pc = (anchor c.cpu .add).pc := go.pc
    cases i <;> simp [Image.addr, BlsFp6Add.RISCV64.Image.addr,
      BlsFp6Add.RISCV64.calleeAddr, pc]
  have code : BlsFp6Add.RISCV64.Placed s s :=
    ⟨fun i => (addr i).symm ▸ placed.image (.addition i), fun i => (addr i).symm ▸ placed.exec (.addition i),
      fun i => (addr i).symm ▸ placed.even (.addition i)⟩
  have sp : BlsFp6Add.RISCV64.stack s = slice (RISCV64.stack c.cpu) 1040 224 := local_window c go.stack
  have table : BlsFp6Add.RISCV64.constants s = shortPool c.cpu := by
    have pc : s.pc = (anchor c.cpu .add).pc := go.pc
    rw [BlsFp6Add.RISCV64.constants, BlsFp6Add.RISCV64.calleeAddr, pc]
    simp only [shortPool, RISCV64.constants, anchor, slice, BitVec.add_zero, BitVec.add_assoc,
      BlsFp6Mul.RISCV64.constants, BlsFpAdd.RISCV64.constantAddr]
    rfl
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion go.output
  have lhs : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion go.first
  have rhs : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (go.second b rfl)
  have inStack (p : Addr) (hit : (BlsFp6Add.RISCV64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    local_in_child c go.stack p hit
  have inOutput (p : Addr) (hit : (destination s).Contains p) : (whole (layout c.cpu).result).Contains p ∨
      (RISCV64.stack c.cpu).Contains p := by
    rw [dst] at hit
    cases d with
    | scratch i => exact .inr (work_inside c p (Crypto.BlsFp12Square.work_inside (valid_layout c) i p hit))
    | result j =>
      exact .inl (coefficient_inside c.resultValid j p hit)
  have bnd : Boundary s := by
    refine {
      evenPC := code.even .caller
      evenLink := go.link
      dstValid := dst.symm ▸ output_valid c d
      leftValid := lhs.symm ▸ operand_valid (valid_layout c) a
      rightValid := rhs.symm ▸ operand_valid (valid_layout c) b
      stackValid := sp.symm ▸ slice_valid _ _ _ c.stackValid (by change 1040+224 ≤ 2240; decide) (by decide)
      constantsValid := table.symm ▸ slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)
      separateLeft := fun p h => child_operand c a p ⟨inStack p h.1, lhs ▸ h.2⟩
      separateRight := fun p h => child_operand c b p ⟨inStack p h.1, rhs ▸ h.2⟩
      separateOutput := ?_
      separateTable := fun p h => c.stackPool p ⟨child_inside c p (inStack p h.1), short_pool_inside c p (table ▸ h.2)⟩
      outputTable := ?_
      aliasLeft := ?_
      aliasRight := ?_
      leftCanonical := ?_
      rightCanonical := ?_
      modulus := ?_
    }
    · intro p h
      rw [dst] at h
      cases d with
      | scratch i => exact child_operand c (.scratch i) p ⟨inStack p h.1, h.2⟩
      | result j =>
        apply (valid_layout c).childOut p
        exact ⟨inStack p h.1, coefficient_inside c.resultValid j p h.2⟩
    · intro p h
      have pool := short_pool_inside c p (table ▸ h.2)
      rcases inOutput p h.1 with outside | inside
      · exact c.resultPool p ⟨outside, pool⟩
      · exact c.stackPool p ⟨inside, pool⟩
    · rw [dst, lhs]
      exact result_alias c d a scratchA
    · rw [dst, rhs]
      exact result_alias c d b scratchB
    · intro i; rw [lhs]; exact lane_bound ca i
    · intro i; rw [rhs]; exact lane_bound cb i
    · rw [table]
      change readWords s.mem ((RISCV64.constants c.cpu).base + 0#64) = _
      rw [BitVec.add_zero]
      exact ctx.modulus
  have grants : BlsFp6Add.RISCV64.Permissions s s := by
    refine {
      left := lhs.symm ▸ operand_read c ctx a
      right := rhs.symm ▸ operand_read c ctx b
      result := dst.symm ▸ output_write c ctx d
      table := ?_
      stackRead := ?_
      stackWrite := ?_
    }
    · rw [table]
      exact fun o a h => ctx.grants _ (shifted_read c.grantsPool 0 48 (by decide)
        (by change 48 ≤ 56; decide) o a h)
    · rw [sp]
      exact fun o a h => ctx.grants _ (shifted_read c.readStack 1040 224 (by decide)
        (by change 1040+224 ≤ 2240; decide) o a h)
    · rw [sp]
      exact fun o a h => ctx.grants _ (shifted_write c.writeStack 1040 224 (by decide)
        (by change 1040+224 ≤ 2240; decide) o a h)
  have run := lift_addition addr (BlsFp6Add.RISCV64.run s bnd code grants)
  have result := BlsFp6Add.RISCV64.serial s bnd
  refine ⟨run, ⟨⟨?_, ?_⟩, result.pc, result.stack, result.restored 2,
    result.restored 3, result.restored 4, run.platform placed _ (.inl rfl),
    run.platform placed _ (.inr rfl)⟩, bnd⟩
  · have val := BlsFp6Add.RISCV64.serial_reference s bnd
    change (readFp6 (BlsFp6Add.RISCV64.fullRun s).mem (d.address (layout c.cpu))).values =
      fromFp6 (Operation.evaluate (read (layout c.cpu) s.mem) (.add a b))
    simp only [Operation.evaluate, read]
    rw [value_add _ _ ca cb]
    unfold BlsFp6Add.RISCV64.leftInput BlsFp6Add.RISCV64.rightInput at val
    rw [dst, lhs, rhs] at val
    exact val
  · intro p noChild noOutput
    exact result.frame p (fun h => noOutput (dst ▸ h)) (fun h => noChild (inStack p h))

end Add

namespace Sub

open Crypto.BlsFp6Sub.RISCV64 (Boundary destination left right)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

theorem execute {base : Addr} (c : Invocation base) {s : CPU} (d : Destination) (a b : Operand)
    (placed : Placed c.cpu s) (ctx : Context c.cpu s)
    (go : Located c.cpu s ⟨d, .subtract a b⟩)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
    (scratchA : ∀ j, d = .result j → ∃ i, a = .scratch i)
    (scratchB : ∀ j, d = .result j → ∃ i, b = .scratch i) :
    Path c.cpu s (BlsFp6Sub.RISCV64.observation s) (BlsFp6Sub.RISCV64.fullRun s) ∧
      ChildResult c.cpu s (BlsFp6Sub.RISCV64.fullRun s) ⟨d, .subtract a b⟩ ∧ Boundary s := by
  have addr (i : BlsFp6Sub.RISCV64.Image) : i.addr s = (Image.subtract i).addr c.cpu := by
    have pc : s.pc = (anchor c.cpu .subtract).pc := go.pc
    cases i <;> simp [Image.addr, BlsFp6Sub.RISCV64.Image.addr,
      BlsFp6Sub.RISCV64.calleeAddr, pc]
  have code : BlsFp6Sub.RISCV64.Placed s s :=
    ⟨fun i => (addr i).symm ▸ placed.image (.subtract i), fun i => (addr i).symm ▸ placed.exec (.subtract i),
      fun i => (addr i).symm ▸ placed.even (.subtract i)⟩
  have sp : BlsFp6Sub.RISCV64.stack s = slice (RISCV64.stack c.cpu) 1040 224 := local_window c go.stack
  have table : BlsFp6Sub.RISCV64.constants s = shortPool c.cpu := by
    have pc : s.pc = (anchor c.cpu .subtract).pc := go.pc
    rw [BlsFp6Sub.RISCV64.constants, BlsFp6Sub.RISCV64.calleeAddr, pc]
    simp only [shortPool, RISCV64.constants, anchor, slice, BitVec.add_zero, BitVec.add_assoc,
      BlsFp6Mul.RISCV64.constants, BlsFpSub.RISCV64.constantAddr]
    rfl
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion go.output
  have lhs : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion go.first
  have rhs : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (go.second b rfl)
  have inStack (p : Addr) (hit : (BlsFp6Sub.RISCV64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    local_in_child c go.stack p hit
  have inOutput (p : Addr) (hit : (destination s).Contains p) : (whole (layout c.cpu).result).Contains p ∨
      (RISCV64.stack c.cpu).Contains p := by
    rw [dst] at hit
    cases d with
    | scratch i => exact .inr (work_inside c p (Crypto.BlsFp12Square.work_inside (valid_layout c) i p hit))
    | result j =>
      exact .inl (coefficient_inside c.resultValid j p hit)
  have bnd : Boundary s := by
    refine {
      evenPC := code.even .caller
      evenLink := go.link
      dstValid := dst.symm ▸ output_valid c d
      leftValid := lhs.symm ▸ operand_valid (valid_layout c) a
      rightValid := rhs.symm ▸ operand_valid (valid_layout c) b
      stackValid := sp.symm ▸ slice_valid _ _ _ c.stackValid (by change 1040+224 ≤ 2240; decide) (by decide)
      constantsValid := table.symm ▸ slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)
      separateLeft := fun p h => child_operand c a p ⟨inStack p h.1, lhs ▸ h.2⟩
      separateRight := fun p h => child_operand c b p ⟨inStack p h.1, rhs ▸ h.2⟩
      separateOutput := ?_
      separateTable := fun p h => c.stackPool p ⟨child_inside c p (inStack p h.1), short_pool_inside c p (table ▸ h.2)⟩
      outputTable := ?_
      aliasLeft := ?_
      aliasRight := ?_
      leftCanonical := ?_
      rightCanonical := ?_
      modulus := ?_
    }
    · intro p h
      rw [dst] at h
      cases d with
      | scratch i => exact child_operand c (.scratch i) p ⟨inStack p h.1, h.2⟩
      | result j =>
        apply (valid_layout c).childOut p
        exact ⟨inStack p h.1, coefficient_inside c.resultValid j p h.2⟩
    · intro p h
      have pool := short_pool_inside c p (table ▸ h.2)
      rcases inOutput p h.1 with outside | inside
      · exact c.resultPool p ⟨outside, pool⟩
      · exact c.stackPool p ⟨inside, pool⟩
    · rw [dst, lhs]
      exact result_alias c d a scratchA
    · rw [dst, rhs]
      exact result_alias c d b scratchB
    · intro i; rw [lhs]; exact lane_bound ca i
    · intro i; rw [rhs]; exact lane_bound cb i
    · rw [table]
      change readWords s.mem ((RISCV64.constants c.cpu).base + 0#64) = _
      rw [BitVec.add_zero]
      exact ctx.modulus
  have grants : BlsFp6Sub.RISCV64.Permissions s s := by
    refine {
      left := lhs.symm ▸ operand_read c ctx a
      right := rhs.symm ▸ operand_read c ctx b
      result := dst.symm ▸ output_write c ctx d
      table := ?_
      stackRead := ?_
      stackWrite := ?_
    }
    · rw [table]
      exact fun o a h => ctx.grants _ (shifted_read c.grantsPool 0 48 (by decide)
        (by change 48 ≤ 56; decide) o a h)
    · rw [sp]
      exact fun o a h => ctx.grants _ (shifted_read c.readStack 1040 224 (by decide)
        (by change 1040+224 ≤ 2240; decide) o a h)
    · rw [sp]
      exact fun o a h => ctx.grants _ (shifted_write c.writeStack 1040 224 (by decide)
        (by change 1040+224 ≤ 2240; decide) o a h)
  have run := lift_subtract addr (BlsFp6Sub.RISCV64.run s bnd code grants)
  have result := BlsFp6Sub.RISCV64.serial s bnd
  refine ⟨run, ⟨⟨?_, ?_⟩, result.pc, result.stack, result.restored 2,
    result.restored 3, result.restored 4, run.platform placed _ (.inl rfl),
    run.platform placed _ (.inr rfl)⟩, bnd⟩
  · have val := BlsFp6Sub.RISCV64.serial_reference s bnd
    change (readFp6 (BlsFp6Sub.RISCV64.fullRun s).mem (d.address (layout c.cpu))).values =
      fromFp6 (Operation.evaluate (read (layout c.cpu) s.mem) (.subtract a b))
    simp only [Operation.evaluate, read]
    rw [value_sub _ _ ca cb]
    unfold BlsFp6Sub.RISCV64.leftInput BlsFp6Sub.RISCV64.rightInput at val
    rw [dst, lhs, rhs] at val
    exact val
  · intro p noChild noOutput
    exact result.frame p (fun h => noOutput (dst ▸ h)) (fun h => noChild (inStack p h))

end Sub

end Crypto.BlsFp12Square.RISCV64
