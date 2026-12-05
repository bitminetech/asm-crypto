import Proofs.BlsFp12MulLine.RISCVShortBounds
import Proofs.BlsFp12MulLine.RISCVPlatform
import Proofs.BlsFp6Add.RISCVTrace
import Proofs.BlsFp6Add.RISCVReturn
import Proofs.BlsFp6Sub.RISCVTrace
import Proofs.BlsFp6Sub.RISCVReturn

namespace Crypto.BlsFp12MulLine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Mul (value_add value_sub)
open Crypto.BlsFp6Neg (fullRegion readFp6 readFp2 coefficientRegion)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

theorem wide_output_held {base : Addr} (c : Invocation base) (a : Fp6Slot) (p : Addr) :
    (fullRegion (a.address (layout c.cpu))).Contains p →
      (layout c.cpu).stateRegion.Contains p ∨ (stack c.cpu).Contains p := by
  intro hit
  have held := a.inside (valid_layout c) p hit
  cases a with
  | accumulator i => exact .inl held
  | scratch i => exact .inr (work_inside c p held)

set_option maxHeartbeats 5000000

private theorem wide_window (s : CPU) (i : Fin 3) :
    fullRegion ((Fp6Slot.scratch i).address (layout s)) = slice (stack s) (384 + 96 * (3 * i.val + 0)) 288 := by
  change slice (layout s).workRegion (96 * (3 * i.val + 0)) 288 = _
  rw [work_slice]
  simp only [slice, BitVec.add_assoc, BitVec.ofNat_add]

theorem wide_read {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s) (a : Fp6Slot) :
    ReadWindow (fullRegion (a.address (layout c.cpu))) s.mem := by
  have init : ReadWindow (fullRegion (a.address (layout c.cpu))) c.cpu.mem := by
    cases a with
    | accumulator i =>
      exact shifted_read c.readState (96 * (3 * i.val + 0)) 288 (by omega)
        ((Fp6Slot.accumulator i).offset_fits (layout c.cpu))
    | scratch i =>
      rw [wide_window]
      exact shifted_read c.readStack _ 288 (by omega) (by change _ ≤ 1840; have := i.isLt; omega)
  exact fun o a f => ctx.grants _ (init o a f)

theorem wide_write {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c.cpu s) (d : Fp6Slot) :
    WriteWindow (fullRegion (d.address (layout c.cpu))) s.mem := by
  have init : WriteWindow (fullRegion (d.address (layout c.cpu))) c.cpu.mem := by
    cases d with
    | accumulator i =>
      exact shifted_write c.writeState (96 * (3 * i.val + 0)) 288 (by omega)
        ((Fp6Slot.accumulator i).offset_fits (layout c.cpu))
    | scratch i =>
      rw [wide_window]
      exact shifted_write c.writeStack _ 288 (by omega) (by change _ ≤ 1840; have := i.isLt; omega)
  exact fun o a f => ctx.grants _ (init o a f)

theorem local_stack {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).scratch) :
    (⟨s.reg 2#5 - 224#64, 224⟩ : Region) = slice (layout c.cpu).child 160 224 := by
  change (⟨s.reg 2#5 - 224#64, 224⟩ : Region) = ⟨c.cpu.reg 2#5 - 1840#64 + 160#64, 224⟩
  rw [sp]
  apply congrArg (fun p => Region.mk p 224)
  change c.cpu.reg 2#5 - 1456#64 - 224#64 = _
  bv_omega

theorem local_window {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).scratch) :
    (⟨s.reg 2#5 - 224#64, 224⟩ : Region) = slice (stack c.cpu) 160 224 := by
  rw [local_stack c sp, child_slice]
  simp [slice, BitVec.add_zero]

theorem local_in_child {base : Addr} (c : Invocation base) {s : CPU}
    (sp : s.reg 2#5 = (layout c.cpu).scratch) (p : Addr)
    (hit : (⟨s.reg 2#5 - 224#64, 224⟩ : Region).Contains p) : (layout c.cpu).child.Contains p := by
  have valid : (layout c.cpu).child.Valid := by
    rw [child_slice]
    exact slice_valid _ _ _ c.stackValid (by change 384 ≤ 1840; decide) (by decide)
  exact slice_inside _ _ _ valid (by change 160 + 224 ≤ 384; decide) (by decide) p
    ((local_stack c sp) ▸ hit)

theorem lane_bound {m : Memory} {p : Addr} (h : (readFp6 m p).canonical) (i : Fin 3) :
    (readFp2 m (coefficientRegion p i).base).canonical := by
  obtain ⟨a, b, c⟩ := h
  fin_cases i
  · exact a
  · exact b
  · exact c

namespace Add6

open Crypto.BlsFp6Add.RISCV64 (Boundary destination left right)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

theorem execute {base : Addr} (c : Invocation base) {s : CPU} (d a b : Fp6Slot)
    (placed : Placed c.cpu s) (ctx : Context c.cpu s)
    (go : Located c.cpu s (.fp6 d (.add a b)))
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
    :
    Path c.cpu s (BlsFp6Add.RISCV64.observation s) (BlsFp6Add.RISCV64.fullRun s) ∧
      ChildResult c.cpu s (BlsFp6Add.RISCV64.fullRun s) (.fp6 d (.add a b)) ∧ Boundary s := by
  have addr (i : BlsFp6Add.RISCV64.Image) : i.addr s = (Image.addition6 i).addr c.cpu := by
    have pc : s.pc = (anchor c.cpu .add6).pc := go.pc
    cases i <;> simp [Image.addr, BlsFp6Add.RISCV64.Image.addr,
      BlsFp6Add.RISCV64.calleeAddr, pc]
  have code : BlsFp6Add.RISCV64.Placed s s :=
    ⟨fun i => (addr i).symm ▸ placed.image (.addition6 i), fun i => (addr i).symm ▸ placed.exec (.addition6 i),
      fun i => (addr i).symm ▸ placed.even (.addition6 i)⟩
  have sp : BlsFp6Add.RISCV64.stack s = slice (RISCV64.stack c.cpu) 160 224 := local_window c go.stack
  have table : BlsFp6Add.RISCV64.constants s = shortPool c.cpu := by
    have pc : s.pc = (anchor c.cpu .add6).pc := go.pc
    rw [short_pool_base, BlsFp6Add.RISCV64.constants, BlsFp6Add.RISCV64.calleeAddr, pc]
    simp only [shortPool, RISCV64.constants, anchor, slice, BitVec.add_zero, BitVec.add_assoc,
      BlsFp6Mul.RISCV64.constants, BlsFpAdd.RISCV64.constantAddr]
    rfl
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion go.output
  have lhs : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion go.first
  have rhs : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (go.second (b.operand 0) rfl)
  have inStack (p : Addr) (hit : (BlsFp6Add.RISCV64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    local_in_child c go.stack p hit
  have inOutput (p : Addr) (hit : (destination s).Contains p) :=
    wide_output_held c d p (dst ▸ hit)
  have bnd : Boundary s := by
    refine {
      evenPC := code.even .caller
      evenLink := go.link
      dstValid := dst.symm ▸ d.valid (valid_layout c)
      leftValid := lhs.symm ▸ a.valid (valid_layout c)
      rightValid := rhs.symm ▸ b.valid (valid_layout c)
      stackValid := sp.symm ▸ slice_valid _ _ _ c.stackValid (by change 160+224 ≤ 1840; decide) (by decide)
      constantsValid := table.symm ▸ slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)
      separateLeft := fun p h => a.child_apart (valid_layout c) p ⟨inStack p h.1, lhs ▸ h.2⟩
      separateRight := fun p h => b.child_apart (valid_layout c) p ⟨inStack p h.1, rhs ▸ h.2⟩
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
      exact d.child_apart (valid_layout c) p ⟨inStack p h.1, dst ▸ h.2⟩
    · intro p h
      have pool := short_pool_inside c p (table ▸ h.2)
      rcases inOutput p h.1 with outside | inside
      · exact c.statePool p ⟨outside, pool⟩
      · exact c.stackPool p ⟨inside, pool⟩
    · rw [dst, lhs]
      exact Fp6Slot.alias (valid_layout c) d a
    · rw [dst, rhs]
      exact Fp6Slot.alias (valid_layout c) d b
    · intro i; rw [lhs]; exact lane_bound ca i
    · intro i; rw [rhs]; exact lane_bound cb i
    · rw [table]
      change readWords s.mem ((RISCV64.constants c.cpu).base + 0#64) = _
      rw [BitVec.add_zero]
      exact ctx.modulus
  have grants : BlsFp6Add.RISCV64.Permissions s s := by
    refine {
      left := lhs.symm ▸ wide_read c ctx a
      right := rhs.symm ▸ wide_read c ctx b
      result := dst.symm ▸ wide_write c ctx d
      table := ?_
      stackRead := ?_
      stackWrite := ?_
    }
    · rw [table]
      exact fun o a h => ctx.grants _ (shifted_read c.grantsPool 0 48 (by decide)
        (by change 48 ≤ 56; decide) o a h)
    · rw [sp]
      exact fun o a h => ctx.grants _ (shifted_read c.readStack 160 224 (by decide)
        (by change 160+224 ≤ 1840; decide) o a h)
    · rw [sp]
      exact fun o a h => ctx.grants _ (shifted_write c.writeStack 160 224 (by decide)
        (by change 160+224 ≤ 1840; decide) o a h)
  have run := lift_addition6 addr (BlsFp6Add.RISCV64.run s bnd code grants)
  have result := BlsFp6Add.RISCV64.serial s bnd
  refine ⟨run, ⟨⟨?_, ?_⟩, result.pc, result.stack, result.restored 2,
    result.restored 3, result.restored 4, run.platform placed _ (.inl rfl),
    run.platform placed _ (.inr rfl)⟩, bnd⟩
  · have val := BlsFp6Add.RISCV64.serial_reference s bnd
    refine ⟨read6 (layout c.cpu) s.mem a + read6 (layout c.cpu) s.mem b, ?_, ?_⟩
    · simp only [Op6.eval, slots_read6]
      rfl
    · change (readFp6 (BlsFp6Add.RISCV64.fullRun s).mem (d.address (layout c.cpu))).values = _
      change _ = fromFp6 (toFp6 (readFp6 s.mem (a.address (layout c.cpu))).bytes +
        toFp6 (readFp6 s.mem (b.address (layout c.cpu))).bytes)
      rw [value_add _ _ ca cb]
      unfold BlsFp6Add.RISCV64.leftInput BlsFp6Add.RISCV64.rightInput at val
      rw [dst, lhs, rhs] at val
      exact val
  · intro p noChild noOutput
    change ¬(fullRegion (d.address (layout c.cpu))).Contains p at noOutput
    exact result.frame p (fun h => noOutput (dst ▸ h)) (fun h => noChild (inStack p h))

end Add6

namespace Sub6

open Crypto.BlsFp6Sub.RISCV64 (Boundary destination left right)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

theorem execute {base : Addr} (c : Invocation base) {s : CPU} (d a b : Fp6Slot)
    (placed : Placed c.cpu s) (ctx : Context c.cpu s)
    (go : Located c.cpu s (.fp6 d (.subtract a b)))
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
    :
    Path c.cpu s (BlsFp6Sub.RISCV64.observation s) (BlsFp6Sub.RISCV64.fullRun s) ∧
      ChildResult c.cpu s (BlsFp6Sub.RISCV64.fullRun s) (.fp6 d (.subtract a b)) ∧ Boundary s := by
  have addr (i : BlsFp6Sub.RISCV64.Image) : i.addr s = (Image.subtract6 i).addr c.cpu := by
    have pc : s.pc = (anchor c.cpu .subtract6).pc := go.pc
    cases i <;> simp [Image.addr, BlsFp6Sub.RISCV64.Image.addr,
      BlsFp6Sub.RISCV64.calleeAddr, pc]
  have code : BlsFp6Sub.RISCV64.Placed s s :=
    ⟨fun i => (addr i).symm ▸ placed.image (.subtract6 i), fun i => (addr i).symm ▸ placed.exec (.subtract6 i),
      fun i => (addr i).symm ▸ placed.even (.subtract6 i)⟩
  have sp : BlsFp6Sub.RISCV64.stack s = slice (RISCV64.stack c.cpu) 160 224 := local_window c go.stack
  have table : BlsFp6Sub.RISCV64.constants s = shortPool c.cpu := by
    have pc : s.pc = (anchor c.cpu .subtract6).pc := go.pc
    rw [short_pool_base, BlsFp6Sub.RISCV64.constants, BlsFp6Sub.RISCV64.calleeAddr, pc]
    simp only [shortPool, RISCV64.constants, anchor, slice, BitVec.add_zero, BitVec.add_assoc,
      BlsFp6Mul.RISCV64.constants, BlsFpSub.RISCV64.constantAddr]
    rfl
  have dst : destination s = fullRegion (d.address (layout c.cpu)) := congrArg fullRegion go.output
  have lhs : left s = fullRegion (a.address (layout c.cpu)) := congrArg fullRegion go.first
  have rhs : right s = fullRegion (b.address (layout c.cpu)) := congrArg fullRegion (go.second (b.operand 0) rfl)
  have inStack (p : Addr) (hit : (BlsFp6Sub.RISCV64.stack s).Contains p) : (layout c.cpu).child.Contains p :=
    local_in_child c go.stack p hit
  have inOutput (p : Addr) (hit : (destination s).Contains p) :=
    wide_output_held c d p (dst ▸ hit)
  have bnd : Boundary s := by
    refine {
      evenPC := code.even .caller
      evenLink := go.link
      dstValid := dst.symm ▸ d.valid (valid_layout c)
      leftValid := lhs.symm ▸ a.valid (valid_layout c)
      rightValid := rhs.symm ▸ b.valid (valid_layout c)
      stackValid := sp.symm ▸ slice_valid _ _ _ c.stackValid (by change 160+224 ≤ 1840; decide) (by decide)
      constantsValid := table.symm ▸ slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)
      separateLeft := fun p h => a.child_apart (valid_layout c) p ⟨inStack p h.1, lhs ▸ h.2⟩
      separateRight := fun p h => b.child_apart (valid_layout c) p ⟨inStack p h.1, rhs ▸ h.2⟩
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
      exact d.child_apart (valid_layout c) p ⟨inStack p h.1, dst ▸ h.2⟩
    · intro p h
      have pool := short_pool_inside c p (table ▸ h.2)
      rcases inOutput p h.1 with outside | inside
      · exact c.statePool p ⟨outside, pool⟩
      · exact c.stackPool p ⟨inside, pool⟩
    · rw [dst, lhs]
      exact Fp6Slot.alias (valid_layout c) d a
    · rw [dst, rhs]
      exact Fp6Slot.alias (valid_layout c) d b
    · intro i; rw [lhs]; exact lane_bound ca i
    · intro i; rw [rhs]; exact lane_bound cb i
    · rw [table]
      change readWords s.mem ((RISCV64.constants c.cpu).base + 0#64) = _
      rw [BitVec.add_zero]
      exact ctx.modulus
  have grants : BlsFp6Sub.RISCV64.Permissions s s := by
    refine {
      left := lhs.symm ▸ wide_read c ctx a
      right := rhs.symm ▸ wide_read c ctx b
      result := dst.symm ▸ wide_write c ctx d
      table := ?_
      stackRead := ?_
      stackWrite := ?_
    }
    · rw [table]
      exact fun o a h => ctx.grants _ (shifted_read c.grantsPool 0 48 (by decide)
        (by change 48 ≤ 56; decide) o a h)
    · rw [sp]
      exact fun o a h => ctx.grants _ (shifted_read c.readStack 160 224 (by decide)
        (by change 160+224 ≤ 1840; decide) o a h)
    · rw [sp]
      exact fun o a h => ctx.grants _ (shifted_write c.writeStack 160 224 (by decide)
        (by change 160+224 ≤ 1840; decide) o a h)
  have run := lift_subtract6 addr (BlsFp6Sub.RISCV64.run s bnd code grants)
  have result := BlsFp6Sub.RISCV64.serial s bnd
  refine ⟨run, ⟨⟨?_, ?_⟩, result.pc, result.stack, result.restored 2,
    result.restored 3, result.restored 4, run.platform placed _ (.inl rfl),
    run.platform placed _ (.inr rfl)⟩, bnd⟩
  · have val := BlsFp6Sub.RISCV64.serial_reference s bnd
    refine ⟨read6 (layout c.cpu) s.mem a - read6 (layout c.cpu) s.mem b, ?_, ?_⟩
    · simp only [Op6.eval, slots_read6]
      rfl
    · change (readFp6 (BlsFp6Sub.RISCV64.fullRun s).mem (d.address (layout c.cpu))).values = _
      change _ = fromFp6 (toFp6 (readFp6 s.mem (a.address (layout c.cpu))).bytes -
        toFp6 (readFp6 s.mem (b.address (layout c.cpu))).bytes)
      rw [value_sub _ _ ca cb]
      unfold BlsFp6Sub.RISCV64.leftInput BlsFp6Sub.RISCV64.rightInput at val
      rw [dst, lhs, rhs] at val
      exact val
  · intro p noChild noOutput
    change ¬(fullRegion (d.address (layout c.cpu))).Contains p at noOutput
    exact result.frame p (fun h => noOutput (dst ▸ h)) (fun h => noChild (inStack p h))

end Sub6

end Crypto.BlsFp12MulLine.RISCV64
