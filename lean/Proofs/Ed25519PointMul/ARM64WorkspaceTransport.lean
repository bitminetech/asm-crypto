import Proofs.Ed25519PointMul.ARM64Workspace

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (extraScalar localInstruction)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PublicKey.ARM64 (SelectInput scalarAddress scalarSelected)
open Crypto.SHA512Block.RISCV64 (wordOffset)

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


theorem keepsReadable {Image : Type} {source : Image → Program} {s out : State} {events}
    (path : LinkedExecution source s events out) (p : Word) (n : Nat)
    (ready : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
  induction path with
  | nil => exact ready
  | @step before after instr routine rest admitted live site fetched tail ih =>
    apply ih
    cases admitted with
    | localStep ok => exact local_readable instr before p n ok ready
    | call => exact ready
    | pure effect => simpa only [effect.keepsMemory] using ready

theorem keepsWritable {Image : Type} {source : Image → Program} {s out : State} {events}
    (path : LinkedExecution source s events out) (p : Word) (n : Nat)
    (ready : s.mem.canWrite p n = true) : out.mem.canWrite p n = true := by
  unfold Memory.canWrite at ready ⊢
  apply (allPerm_true_iff _ _ _ _).mpr
  intro j fits
  rw [path.keeps_permissions]
  exact (allPerm_true_iff _ _ _ _).mp ready j fits

theorem RoundWorkspace.transportFrom {base : Word} {s src out : State} {events}
    (c : RoundWorkspace base src) (path : LinkedExecution (image base) s events out)
    (sp : out.sp = src.sp) (start : s.mem = src.mem)
    (coeff : ∀ p, (PointAdd.ARM64.coefficientRegion (addBase base)).Contains p →
      out.mem.cells p = src.mem.cells p) : RoundWorkspace base out := by
  have stack : roundStack out = roundStack src := by unfold roundStack; rw [sp]
  refine ⟨sp.symm ▸ c.low, sp.symm ▸ c.high, ?_, c.baseAligned, ?_, ?_,
    stack.symm ▸ c.doubleDisjoint, stack.symm ▸ c.addDisjoint, stack.symm ▸ c.coefficientDisjoint,
    path.keeps_code (start.symm ▸ c.doubleText), fun op => path.keeps_code (start.symm ▸ c.doubleChild op),
    c.doubleFits, c.doubleChildFits, path.keeps_code (start.symm ▸ c.addText), fun op => path.keeps_code (start.symm ▸ c.addChild op),
    c.addFits, c.addChildFits, c.coefficientFits, ?_, fun p hp => keepsReadable path p 1 (start.symm ▸ c.coefficientRead p hp)⟩
  · change (out.sp &&& 15#64 == 0#64) = true
    rw [sp]
    exact c.aligned
  · rw [stack]
    exact fun p hp => keepsReadable path p 1 (start.symm ▸ c.read p hp)
  · rw [stack]
    exact fun p hp => keepsWritable path p 1 (start.symm ▸ c.write p hp)
  · intro j
    have inside := caller_region_contains_offset _ c.coefficientFits j.val j.isLt
    rw [read8_of_cell _ (coeff _ inside)]
    exact c.coefficientLoaded j

theorem RoundWorkspace.transport {base : Word} {s out : State} {events}
    (c : RoundWorkspace base s) (path : LinkedExecution (image base) s events out)
    (sp : out.sp = s.sp) (coeff : ∀ p, (PointAdd.ARM64.coefficientRegion (addBase base)).Contains p →
      out.mem.cells p = s.mem.cells p) : RoundWorkspace base out :=
  c.transportFrom path sp rfl coeff

end Crypto.Ed25519.PointMul.ARM64
