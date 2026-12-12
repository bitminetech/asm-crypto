import Proofs.KzgRootsOfUnity.Qualified.ARMPlatform
import Proofs.KzgRootsOfUnity.Qualified.ARMBorrow
import Proofs.BlsFp12Mul.ARMViewReplay

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.ARM64

open Arm64 (State)
open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection observedAccessEvent projection_read64)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.Kzg.FrPow.RISCV64 (block_read_same)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

theorem scoped_reference_with_fpcr {base : Word} {s : State} {order : Nat}
    (a : ScopedInvocation base s order)
    (env : BorrowEnvironment (scope base s order) (fun _ => True)) (fpcr : BitVec 32) :
    ∃ out events, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨s, fpcr⟩ events ⟨out, fpcr⟩ ∧
      events.length ≤ stepBound order ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
      out.status = .Running ∧ out.readReg64 .x0 = 0 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      RegisterFrame platformRegister s out ∧ Prefix out.mem (s.readReg64 .x1) order order ∧
      (∀ p, (scope base s order).shared p → out.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ events, CallAccess (scope base s order) (observedAccessEvent e) := by
  obtain ⟨serialOut, events, run, bound, pc, sp, live, status, saves, table, frame⟩ := serial a
  obtain ⟨regs, vectors, flags, thread⟩ := path_preserves_platform run
  have allowed := run.borrowed_accesses a.permissions
  obtain ⟨out, scheduled, cpu, cells⟩ :=
    run.scheduled_owned env allowed 0 s rfl (fun _ _ => rfl)
  have reg (r : Arm64.Reg) : out.readReg64 r = serialOut.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun st => st.readReg64 r) cpu).symm
  refine ⟨out, events, lift_schedule scheduled fpcr, bound, (congrArg State.pc cpu).symm.trans pc,
    (congrArg State.sp cpu).symm.trans sp, (congrArg State.status cpu).symm.trans live,
    (reg _).trans status, fun i => (reg _).trans (saves i), ?_, ?_, ?_, allowed⟩
  · exact ⟨fun i h => (reg _).trans (regs i h),
      (congrArg State.vregs cpu).symm.trans vectors,
      (congrArg State.fpsr cpu).symm.trans flags,
      (congrArg State.tpidrEl0 cpu).symm.trans thread⟩
  · intro i index
    have read := block_read_same (element (s.readReg64 .x1) i)
      (element_valid a.destinationValid index) (by rfl)
      (fun p h => (cells p (.inr (.inr (element_contains a.destinationValid index h)))).symm)
    exact (congrArg Crypto.P256.ModAdd.Words.value read).trans (table i index)
  · rintro p ⟨r, entry, member⟩
    have shared : (scope base s order).shared p := ⟨r, entry, member⟩
    exact (cells p (.inl shared)).symm.trans (frame p
      (fun h => a.stackFixed r entry p ⟨h, member⟩)
      (fun h => a.outputFixed r entry p ⟨h, member⟩))

theorem reference_with_fpcr {base : Word} {s : State} {order : Nat}
    (a : Invocation base s order)
    (env : BorrowEnvironment (scope base s order) (fun _ => True)) (fpcr : BitVec 32) :
    ∃ out events, FramedSchedule (imageAt base) env modelStep (modelEnvironment env) 0
        ⟨s, fpcr⟩ events ⟨out, fpcr⟩ ∧
      events.length ≤ stepBound order ∧ out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧
      out.status = .Running ∧ out.readReg64 .x0 = 0 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      RegisterFrame platformRegister s out ∧ Prefix out.mem (s.readReg64 .x1) order order ∧
      (∀ p, (scope base s order).shared p → out.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ events, CallAccess (scope base s order) (observedAccessEvent e) := by
  have borrowed := a.borrowed
  obtain ⟨smallOut, events, smallRun, bound, pc, sp, live, status, saves, table, _⟩ := serial borrowed
  obtain ⟨serialOut, run, same, frame⟩ := Crypto.BlsFp12Mul.ARM64.restore_linked_path smallRun s
    (show borrowedState base s order = _ from rfl)
  obtain ⟨regs, vectors, flags, thread⟩ := path_preserves_platform run
  have allowed : ∀ e ∈ events, CallAccess (scope base s order) (observedAccessEvent e) :=
    smallRun.borrowed_accesses borrowed.permissions
  have pcActual : serialOut.pc = s.readReg64 .lr := by rw [same] at pc; exact pc
  have spActual : serialOut.sp = s.sp := by rw [same] at sp; exact sp
  have liveActual : serialOut.status = .Running := by rw [same] at live; exact live
  have statusActual : serialOut.readReg64 .x0 = 0 := by rw [same] at status; exact status
  have savesActual (i : Fin 12) : serialOut.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val) := by
    have h := saves i
    rw [same] at h
    exact h
  have tableActual : Prefix serialOut.mem (s.readReg64 .x1) order order := by
    rw [same] at table
    intro i hit
    have h := table i hit
    change (readLimbs (Crypto.BlsFp6Mul.RISCV64.restrictMem (scope base s order) serialOut.mem)
      (element (s.readReg64 .x1) i).base).value = _ at h
    simpa only [readLimbs, Crypto.P256.ModAdd.RISCV64.readLimbs, Crypto.P256.ModAdd.RISCV64.wordAt,
      Crypto.BlsFp6Mul.RISCV64.restricted_read64] using h
  obtain ⟨out, scheduled, cpu, cells⟩ :=
    run.scheduled_owned env allowed 0 s rfl (fun _ _ => rfl)
  have reg (r : Arm64.Reg) : out.readReg64 r = serialOut.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun st => st.readReg64 r) cpu).symm
  refine ⟨out, events, lift_schedule scheduled fpcr, bound, (congrArg State.pc cpu).symm.trans pcActual,
    (congrArg State.sp cpu).symm.trans spActual, (congrArg State.status cpu).symm.trans liveActual,
    (reg _).trans statusActual, fun i => (reg _).trans (savesActual i), ?_, ?_, ?_, allowed⟩
  · exact ⟨fun i h => (reg _).trans (regs i h),
      (congrArg State.vregs cpu).symm.trans vectors,
      (congrArg State.fpsr cpu).symm.trans flags,
      (congrArg State.tpidrEl0 cpu).symm.trans thread⟩
  · intro i index
    have read := block_read_same (element (s.readReg64 .x1) i)
      (element_valid a.destinationValid index) (by rfl)
      (fun p h => (cells p (.inr (.inr (element_contains a.destinationValid index h)))).symm)
    exact (congrArg Crypto.P256.ModAdd.Words.value read).trans (tableActual i index)
  · rintro p ⟨r, entry, member⟩
    have shared : (scope base s order).shared p := ⟨r, entry, member⟩
    exact (cells p (.inl shared)).symm.trans (frame p (fun h => h.elim
      (fun onStack => a.stackFixed r entry p ⟨onStack, member⟩)
      (fun onOutput => a.outputFixed r entry p ⟨onOutput, member⟩)))

end Crypto.Kzg.RootsOfUnity.Qualified.ARM64
