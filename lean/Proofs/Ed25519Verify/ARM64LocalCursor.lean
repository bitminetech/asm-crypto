import Proofs.Ed25519Verify.ARM64Cursor

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.BlsFp12Mul.ARM64 (view)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.Ed25519.PointEncode.ARM64 (platformCompose)
open Crypto.Ed25519.Sign.ARM64.Expander (platformFromProjection)

structure LocalStage (base : BitVec 64) (child : BorrowScope) (before : State) (target : Nat)
    (trace : List InstructionObservation) (endView : State) : Prop where
  native : LinkedExecution (rootImage base) (view child before) trace endView
  pc : endView.pc = base + BitVec.ofNat 64 target
  live : endView.status = .Running
  sp : endView.sp = before.sp
  arguments : endView.readReg64 .x19 = before.readReg64 .x19 ∧ endView.readReg64 .x20 = before.readReg64 .x20 ∧
    endView.readReg64 .x21 = before.readReg64 .x21 ∧ endView.readReg64 .x22 = before.readReg64 .x22
  abi : NativeABIFields before endView

theorem schedule_stage {base parent child original before offset target trace endView text}
    (cursor : RootCursor base parent original before offset)
    (q : PreludeInput base parent original text)
    (phase : LocalStage base child before target trace endView)
    (includes : ∀ p, child.protected p → parent.protected p)
    (writable : ∀ p, child.exclusive p → parent.exclusive p)
    (within : ∀ p, child.exclusive p → (workArea original.sp).Contains p)
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) (fpcr : BitVec 32) :
    ∃ after,
      Schedule env tick ⟨before, fpcr⟩ trace ⟨after, fpcr⟩ ∧ RootCursor base parent original after target ∧
      CPUProjection endView = CPUProjection after ∧ (∀ p, parent.protected p → endView.mem.read8 p = after.mem.read8 p) ∧
      (∀ p, parent.protected p → ¬child.exclusive p → after.mem.cells p = before.mem.cells p) := by
  obtain ⟨out, serial, schedule, _, viewEnd, fields, cells, _, stable⟩ :=
    schedule_narrow phase.native includes writable env tick
  have reg (r : Reg) : out.readReg64 r = endView.readReg64 r :=
    (projection_read64 out r).symm.trans ((congrArg (fun s : State => s.readReg64 r) fields).symm.trans
      (projection_read64 endView r))
  have sp : out.sp = endView.sp := by simpa only [projection_sp] using (congrArg State.sp fields).symm
  have pc : out.pc = endView.pc := by simpa only [projection_pc] using (congrArg State.pc fields).symm
  have live : out.status = endView.status := by simpa only [projection_status] using (congrArg State.status fields).symm
  obtain ⟨a,b,c,d⟩ := phase.arguments
  have arguments : out.readReg64 .x19 = before.readReg64 .x19 ∧ out.readReg64 .x20 = before.readReg64 .x20 ∧
      out.readReg64 .x21 = before.readReg64 .x21 ∧ out.readReg64 .x22 = before.readReg64 .x22 :=
    ⟨(reg _).trans a, (reg _).trans b, (reg _).trans c, (reg _).trans d⟩
  have abi := platformCompose phase.abi (platformFromProjection fields.symm)
  have after := cursor.advance q (schedule fpcr) (pc.trans phase.pc) (live.trans phase.live)
    (sp.trans phase.sp) arguments abi (fun p owned outside => stable p owned (fun hit => outside (within p hit)))
  have readView (p : Address) : endView.mem.read8 p = serial.mem.read8 p := by
    rw [viewEnd]
    exact Crypto.BlsFp6Mul.RISCV64.restricted_read8 child serial.mem p
  exact ⟨out, schedule fpcr, after, fields,
    fun p own => (readView p).trans (read8_of_cell _ (cells p own)), stable⟩

end Crypto.Ed25519.Verify.ARM64
