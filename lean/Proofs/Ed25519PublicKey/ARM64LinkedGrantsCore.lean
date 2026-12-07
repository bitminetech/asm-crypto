import Proofs.Ed25519PublicKey.ARM64LinkedSchedulingCore

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (canRead_write8 canRead_write32 permittedInstruction)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (extraScalar localInstruction)
open Crypto.X25519.Invert.ARM64 (variableShift skipProduct)
open Crypto.Reference.SHA512Block (Word)

private theorem canRead_writeSized (width : Arm64.MemWidth) (m : Arm64.Memory)
    (dst val addr : Word) (bytes : Nat) (ready : m.canRead addr bytes = true) :
    (m.writeSized width dst val).canRead addr bytes = true := by
  cases width
  · exact canRead_write8 _ _ _ _ _ ready
  · unfold Arm64.Memory.writeSized Arm64.Memory.write16
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ ready)
  · exact canRead_write32 _ _ _ _ _ ready
  · simp only [Arm64.Memory.writeSized]
    repeat' apply canRead_write8
    exact ready

private theorem str_readable (s : Arm64.State) (width : Arm64.MemWidth) (src : Arm64.Reg)
    (mode : Arm64.AddrMode) (p : Word) (bytes : Nat) (ready : s.mem.canRead p bytes = true) :
    (execute (.str width src mode) s).mem.canRead p bytes = true := by
  simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
  repeat' split
  all_goals first | exact ready | exact canRead_writeSized _ _ _ _ _ _ ready

private theorem stp_readable (s : Arm64.State) (width : Arm64.Width) (src1 src2 : Arm64.Reg)
    (mode : Arm64.AddrMode) (p : Word) (bytes : Nat) (ready : s.mem.canRead p bytes = true) :
    (execute (.stp width src1 src2 mode) s).mem.canRead p bytes = true := by
  simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
  repeat' split
  all_goals first
    | exact ready
    | exact canRead_writeSized .W32 _ _ _ _ _ (canRead_writeSized .W32 _ _ _ _ _ ready)
    | exact canRead_writeSized .X64 _ _ _ _ _ (canRead_writeSized .X64 _ _ _ _ _ ready)

set_option maxHeartbeats 5000000 in
private theorem local_readable (i : Arm64.Instr) (s : Arm64.State) (p : Word) (bytes : Nat)
    (form : localInstruction i = true) (ready : s.mem.canRead p bytes = true) :
    (execute i s).mem.canRead p bytes = true := by
  cases i <;> simp only [localInstruction, permittedInstruction, extraScalar, Bool.or_false,
    Bool.false_or, Bool.false_eq_true] at form
  case str width src mode => exact str_readable s width src mode p bytes ready
  case stp width src1 src2 mode => exact stp_readable s width src1 src2 mode p bytes ready
  all_goals
    simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalImm,
      Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift,
      Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execLdr, Arm64.execLdp, Arm64.execAddSubCarry,
      Arm64.execDataProc3, Arm64.execCondSelect]
    repeat' split
    all_goals exact ready

private theorem linked_readable (i : Arm64.Instr) (s : Arm64.State) (p : Word) (bytes : Nat)
    (form : linkedInstruction i = true) (ready : s.mem.canRead p bytes = true) :
    (execute i s).mem.canRead p bytes = true := by
  rw [linkedInstruction, Bool.or_eq_true] at form
  rcases form with localForm | control
  · exact local_readable i s p bytes localForm ready
  cases i <;> simp only [linkedControl, decide_eq_true_eq] at control
  case bl d => exact ready
  all_goals
    rcases control with eq | eq | eq <;> rw [eq] <;>
      simp only [execute, scalarShift, variableShift, skipProduct, Arm64.execInstWithSvc, Arm64.execDataProc2]
    all_goals repeat' split
    all_goals exact ready

theorem LinkedReplay.keepsReadable {s out : Arm64.State} {events}
    (path : LinkedReplay s events out) (addr : Word) (bytes : Nat)
    (ready : s.mem.canRead addr bytes = true) : out.mem.canRead addr bytes = true := by
  induction path with
  | nil => exact ready
  | step form _ _ _ _ ih => exact ih (linked_readable _ _ addr bytes form ready)

theorem LinkedReplay.keepsPermissions {s out : Arm64.State} {events} (path : LinkedReplay s events out)
    (addr : Word) : out.mem.perm addr = s.mem.perm addr := by
  induction path with
  | nil => rfl
  | step form _ _ _ _ ih => exact ih.trans (linked_keeps_permissions form _ addr)

theorem LinkedReplay.keepsWritable {s out : Arm64.State} {events}
    (path : LinkedReplay s events out) (addr : Word) (bytes : Nat)
    (ready : s.mem.canWrite addr bytes = true) : out.mem.canWrite addr bytes = true := by
  unfold Arm64.Memory.canWrite at ready ⊢
  apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
  intro j fits
  rw [path.keepsPermissions]
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp ready j fits

theorem decoded_keepsReadable (code : List Arm64.Instr) (s : Arm64.State) (p : Word) (bytes : Nat)
    (forms : code.all linkedInstruction = true) (ready : s.mem.canRead p bytes = true) :
    (Crypto.ARM64.Imported.runDecoded code s).mem.canRead p bytes = true := by
  induction code generalizing s with
  | nil => exact ready
  | cons i rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at forms
    exact ih _ forms.2 (linked_readable i s p bytes forms.1 ready)

theorem decoded_keepsWritable (code : List Arm64.Instr) (s : Arm64.State) (p : Word) (bytes : Nat)
    (forms : code.all linkedInstruction = true) (ready : s.mem.canWrite p bytes = true) :
    (Crypto.ARM64.Imported.runDecoded code s).mem.canWrite p bytes = true := by
  induction code generalizing s with
  | nil => exact ready
  | cons i rest ih =>
    rw [List.all_cons, Bool.and_eq_true] at forms
    apply ih _ forms.2
    unfold Arm64.Memory.canWrite at ready ⊢
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro j fits
    have same : (Arm64.execInstWithSvc Arm64.noSyscalls i s).mem.perm (p + BitVec.ofNat 64 j) =
        s.mem.perm (p + BitVec.ofNat 64 j) := linked_keeps_permissions forms.1 s _
    rw [same]
    exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp ready j fits

end Crypto.Ed25519.PublicKey.ARM64
