import Proofs.Ed25519Hash.ARM64Completed

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay linkedInstruction linkedControl linked_interleaves scalarShift)
open Crypto.Ed25519.PointEncode.ARM64 (scalarFPCRNeutral)
open Crypto.Poly1305.ARM64 (localInstruction extraScalar)
open Crypto.X25519.Invert.ARM64 (variableShift skipProduct)

theorem linked_scalar {i : Instr} (form : linkedInstruction i = true) :
    scalarFPCRNeutral i = true := by
  simp only [linkedInstruction, Bool.or_eq_true] at form
  rcases form with localForm | control
  · simp [scalarFPCRNeutral, localForm]
  · cases i with
    | bl d => simp [scalarFPCRNeutral]
    | _ =>
      simp only [linkedControl, decide_eq_true_eq] at control
      rcases control with h | h | h <;> rw [h] <;> decide +kernel

structure PlatformFrame (s t : State) : Prop where
  vectors : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  thread : t.tpidrEl0 = s.tpidrEl0
  globals : GlobalTail t = GlobalTail s

theorem PlatformFrame.trans {a b c : State} (x : PlatformFrame a b) (y : PlatformFrame b c) :
    PlatformFrame a c :=
  ⟨y.vectors.trans x.vectors, y.fpsr.trans x.fpsr, y.thread.trans x.thread, y.globals.trans x.globals⟩

private theorem scalar_registers (s : State) (i : Instr) (h : scalarFPCRNeutral i = true) :
    let out := execInstWithSvc noSyscalls i s
    out.vregs = s.vregs ∧ out.fpsr = s.fpsr ∧ out.tpidrEl0 = s.tpidrEl0 := by
  cases i <;> simp only [scalarFPCRNeutral, localInstruction, permittedInstruction, extraScalar,
    Bool.or_eq_true, Bool.false_eq_true] at h
  all_goals try contradiction
  all_goals simp only [execInstWithSvc, execAddSubImm, execLdp, execStp, execLdr, execStr, execAddSubExt,
    execAddSubShift, execAddSubCarry, execMoveWide, execLogicalImm, execDataProc1, execDataProc2, execDataProc3,
    execLogicalShift, execBitfield, execCondSelect, evalAddrMode]
  all_goals repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem linked_platform {s out : State} {events : List InstructionObservation} (path : LinkedReplay s events out) :
    PlatformFrame s out := by
  induction path with
  | nil _ live => exact ⟨rfl, rfl, rfl, rfl⟩
  | @step s out i events image form live declared fetched rest ih =>
    have h := scalar_registers s i (linked_scalar form)
    have globals := (linked_interleaves form (fun _ => True) s s rfl (fun _ _ => rfl)
      (fun _ _ _ _ => trivial) rest.running).2.2
    exact PlatformFrame.trans ⟨h.1, h.2.1, h.2.2, globals⟩ ih

end Crypto.Ed25519.Hash.ARM64
