import Proofs.Ed25519PublicKey.ARM64LinkedSchedulingCore

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (extraScalar localInstruction)
open Crypto.X25519.Invert.ARM64 (variableShift skipProduct)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Reference.SHA512Block (Word)

private theorem writeSize_outside (m : Arm64.Memory) (width : Arm64.MemWidth) (dst p value : Word)
    (outside : ∀ j < width.bytes, p ≠ dst + BitVec.ofNat 64 j) :
    (m.writeSized width dst value).cells p = m.cells p := by
  have dist : width.bytes ≤ (p - dst).toNat := by
    by_contra near
    exact outside _ (by omega) (address_reconstruct dst p).symm
  cases width with
  | B8 => exact cells_write8_outside _ _ _ _ (by simpa using outside 0 (by decide))
  | H16 =>
    have n0 : p ≠ dst := by simpa using outside 0 (by decide)
    have n1 : p ≠ dst + 1#64 := outside 1 (by decide)
    simp [Arm64.Memory.writeSized, Arm64.Memory.write16, n0, n1]
  | W32 => exact write32_cells_outside _ _ _ _ dist
  | X64 => exact write64_cells_outside _ _ _ _ dist

private def AvoidWrite (p : Word) (i : Arm64.Instr) (s : Arm64.State) : Prop :=
  ∀ a ∈ dataAccesses i s, a.write = true → ∀ j < a.bytes, p ≠ a.address + BitVec.ofNat 64 j

private theorem strFrame (s : Arm64.State) (p : Word) (width : Arm64.MemWidth) (src : Arm64.Reg)
    (mode : Arm64.AddrMode) (safe : AvoidWrite p (.str width src mode) s) :
    (execute (.str width src mode) s).mem.cells p = s.mem.cells p := by
  let dst := (Arm64.evalAddrMode s mode).1
  have outside := safe ⟨true, dst, width.bytes⟩ (by simp [dataAccesses, dst]) rfl
  simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
  repeat' split
  all_goals first | rfl | exact writeSize_outside _ _ _ _ _ outside

private theorem stpFrame (s : Arm64.State) (p : Word) (width : Arm64.Width) (src1 src2 : Arm64.Reg)
    (mode : Arm64.AddrMode) (safe : AvoidWrite p (.stp width src1 src2 mode) s) :
    (execute (.stp width src1 src2 mode) s).mem.cells p = s.mem.cells p := by
  let dst := (Arm64.evalAddrMode s mode).1
  let size : Arm64.MemWidth := match width with | .W32 => .W32 | .W64 => .X64
  let step : Word := match width with | .W32 => 4#64 | .W64 => 8#64
  have left : ∀ j < size.bytes, p ≠ dst + BitVec.ofNat 64 j :=
    safe ⟨true, dst, size.bytes⟩ (by cases width <;> simp [dataAccesses, dst, size]) rfl
  have right : ∀ j < size.bytes, p ≠ dst + step + BitVec.ofNat 64 j :=
    safe ⟨true, dst + step, size.bytes⟩ (by cases width <;> simp [dataAccesses, dst, size, step]) rfl
  simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
  repeat' split
  all_goals first
    | rfl
    | exact (writeSize_outside _ size (dst + step) p _ right).trans
        (writeSize_outside _ size dst p _ left)

set_option maxHeartbeats 5000000 in
private theorem localFrame (i : Arm64.Instr) (s : Arm64.State) (p : Word)
    (form : localInstruction i = true) (safe : AvoidWrite p i s) :
    (execute i s).mem.cells p = s.mem.cells p := by
  cases i <;> simp only [localInstruction, permittedInstruction, extraScalar, Bool.or_false,
    Bool.false_or, Bool.false_eq_true] at form
  case str width src mode => exact strFrame s p width src mode safe
  case stp width src1 src2 mode => exact stpFrame s p width src1 src2 mode safe
  all_goals
    simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm,
      Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift,
      Arm64.execAddSubShift, Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execLdr,
      Arm64.execLdp, Arm64.execAddSubCarry, Arm64.execDataProc3, Arm64.execCondSelect]
    repeat' split
    all_goals rfl

private theorem stepFrame (i : Arm64.Instr) (s : Arm64.State) (p : Word)
    (form : linkedInstruction i = true) (safe : AvoidWrite p i s) :
    (execute i s).mem.cells p = s.mem.cells p := by
  rw [linkedInstruction, Bool.or_eq_true] at form
  rcases form with localForm | control
  · exact localFrame i s p localForm safe
  cases i <;> simp only [linkedControl, decide_eq_true_eq] at control
  case bl d => rfl
  all_goals
    rcases control with eq | eq | eq <;> rw [eq] <;>
      simp only [execute, scalarShift, variableShift, skipProduct, Arm64.execInstWithSvc, Arm64.execDataProc2]
    all_goals repeat' split
    all_goals rfl

theorem LinkedReplay.frame {s out : Arm64.State} {events}
    (path : LinkedReplay s events out) (p : Word)
    (safe : ∀ event ∈ events, ¬(observedAccessEvent event).writes p) :
    out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step s out i events image form live decoded fetched rest ih =>
    have first := stepFrame i s p form (fun a access writes j within eq =>
      safe _ List.mem_cons_self ⟨a, access, writes, j, within, eq⟩)
    exact (ih (fun event seen => safe event (List.mem_cons_of_mem _ seen))).trans first

theorem LinkedReplay.frame_outside_exclusive {s out : Arm64.State} {events} {scope : BorrowScope}
    (path : LinkedReplay s events out) (permissions : ScopedPermissions scope s.mem)
    (p : Word) (outside : ¬scope.exclusive p) : out.mem.cells p = s.mem.cells p := by
  apply path.frame p
  intro event seen write
  exact outside (path.borrowed_accesses permissions event seen |>.2.1 p write)

theorem LinkedReplay.scheduledFrame {s out : Arm64.State} {events} {scope : BorrowScope}
    (path : LinkedReplay s events out) (permissions : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) :
    ∃ actualOut, LinkedSchedule env 0 s events actualOut ∧
      CPUProjection out = CPUProjection actualOut ∧ SameCellsOn scope.protected out.mem actualOut.mem ∧
      ∀ p, scope.protected p → ¬scope.exclusive p → actualOut.mem.cells p = s.mem.cells p := by
  obtain ⟨actualOut, schedule, states, cells⟩ :=
    path.scheduled env permissions 0 s rfl (fun _ _ => rfl)
  exact ⟨actualOut, schedule, states, cells, fun p held outside =>
    (cells p held).symm.trans (path.frame_outside_exclusive permissions p outside)⟩

theorem LinkedReplay.keeps_rx_cell {s out : Arm64.State} {events}
    (path : LinkedReplay s events out) (p : Word) (rx : s.mem.perm p = some Arm64.Perm.rx) :
    out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step s out i events image form live decoded fetched rest ih =>
    have step : (execute i s).mem.cells p = s.mem.cells p := by
      apply stepFrame i s p form
      intro a seen write j within
      have grant := linked_accesses form s rest.running a seen
      simp only [DataAccess.Allowed, write, if_true] at grant
      exact writable_ne_rx grant rx j within
    have rxAfter : (execute i s).mem.perm p = some Arm64.Perm.rx :=
      (linked_keeps_permissions form s p).trans rx
    exact (ih rxAfter).trans step

theorem LinkedReplay.keepsCode {s out : Arm64.State} {events}
    (path : LinkedReplay s events out) {image : Arm64.Program} (loaded : image.CodeLoaded s.mem) :
    image.CodeLoaded out.mem := by
  apply codeLoaded_of_cells loaded
  intro i hi
  exact path.keeps_rx_cell _ ((codeLoaded_iff.mp loaded).2.2 i hi).2.1

end Crypto.Ed25519.PublicKey.ARM64
