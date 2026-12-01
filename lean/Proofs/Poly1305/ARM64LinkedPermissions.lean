import Proofs.Poly1305.ARM64Linked
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)

private theorem writeSized_keeps_read (m : Arm64.Memory) (size : Arm64.MemWidth) (p value address : Word) (n : Nat)
    (read : m.canRead address n = true) : (m.writeSized size p value).canRead address n = true := by
  cases size
  · exact canRead_write8 _ _ _ _ _ read
  · unfold Arm64.Memory.writeSized Arm64.Memory.write16
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ read)
  · exact canRead_write32 _ _ _ _ _ read
  · exact canRead_write64 _ _ _ _ _ read

theorem local_keeps_read (i : Arm64.Instr) (allowed : localInstruction i = true) (s : Arm64.State)
    (p : Word) (n : Nat) (read : s.mem.canRead p n = true) : (execute i s).mem.canRead p n = true := by
  cases i <;> simp only [localInstruction, extraScalar, permittedInstruction, Bool.false_or,
    Bool.false_eq_true] at allowed
  case str size rt addr =>
    simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
    repeat' split
    all_goals simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setStatus, Arm64.State.writeReg64]
    all_goals first | exact read | exact writeSized_keeps_read _ _ _ _ _ _ read
  case stp width rt1 rt2 addr =>
    simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
    repeat' split
    all_goals simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setStatus, Arm64.State.writeReg64]
    all_goals first | exact read | exact writeSized_keeps_read _ _ _ _ _ _ (writeSized_keeps_read _ _ _ _ _ _ read)
  all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp, Arm64.execAddSubImm,
    Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift, Arm64.execAddSubShift,
    Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execAddSubCarry, Arm64.execDataProc3, Arm64.execCondSelect]
  all_goals repeat' split
  all_goals exact read

theorem LinkedExecution.keeps_read {base : Word} {s t : Arm64.State} {seen : List InstructionObservation}
    (run : LinkedExecution base s seen t) (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | nil => exact read
  | @step s t i routine seen allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep form => exact local_keeps_read i form s p n read
    | call d => rwa [call_state]

theorem LinkedExecution.keeps_permissions {base : Word} {s t : Arm64.State} {seen : List InstructionObservation}
    (run : LinkedExecution base s seen t) (p : Word) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t i routine seen allowed _ _ _ _ ih =>
    rw [ih]
    cases allowed with
    | localStep form => exact local_permissions i form s p
    | call d => rw [call_state]; rfl

theorem LinkedExecution.keeps_write {base : Word} {s t : Arm64.State} {seen : List InstructionObservation}
    (run : LinkedExecution base s seen t) (p : Word) (n : Nat) : t.mem.canWrite p n = s.mem.canWrite p n :=
  by
    unfold Arm64.Memory.canWrite
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allPerm, run.keeps_permissions, ih]

end Crypto.Poly1305.ARM64
