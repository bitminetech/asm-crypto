import Proofs.BlsFp12Mul.ARMLinked
import Proofs.ARM64.ImportedPermissionView

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (localInstruction local_cases extraScalar)
open Crypto.ChaCha20.ARM64 (execute)

private theorem write_readable (m : Arm64.Memory) (size : Arm64.MemWidth) (base p : Word)
    (value : Word) (n : Nat) (read : m.canRead p n = true) : (m.writeSized size base value).canRead p n = true := by
  cases size
  all_goals
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write16, Arm64.Memory.write32, Arm64.Memory.write64]
    repeat apply canRead_write8
    exact read

private theorem str_readable (size : Arm64.MemWidth) (reg : Arm64.Reg)
    (addr : Arm64.AddrMode) (s : Arm64.State)
    (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    (Arm64.execStr size reg addr s).mem.canRead p n = true := by
  simp only [Arm64.execStr]
  repeat' split
  all_goals
    simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setStatus, Arm64.State.writeReg64]
    first | exact read | exact write_readable _ _ _ _ _ _ read

private theorem stp_readable (size : Arm64.RegWidth) (reg₁ reg₂ : Arm64.Reg)
    (addr : Arm64.AddrMode) (s : Arm64.State)
    (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    (Arm64.execStp size reg₁ reg₂ addr s).mem.canRead p n = true := by
  simp only [Arm64.execStp]
  repeat' split
  all_goals
    simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setStatus, Arm64.State.writeReg64]
    first | exact read | exact write_readable _ _ _ _ _ _ (write_readable _ _ _ _ _ _ read)

theorem local_readable (op : Arm64.Instr) (allowed : localInstruction op = true) (s : Arm64.State)
    (p : Word) (n : Nat) (read : s.mem.canRead p n = true) : (execute op s).mem.canRead p n = true := by
  rcases local_cases allowed with ordinary | extra
  · cases op <;> simp only [permittedInstruction, Bool.false_eq_true] at ordinary
    case str size reg addr => exact str_readable size reg addr s p n read
    case stp size r₁ r₂ addr => exact stp_readable size r₁ r₂ addr s p n read
    all_goals
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp, Arm64.execAddSubImm,
        Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift,
        Arm64.execAddSubShift, Arm64.execAddSubExt, Arm64.execDataProc1]
      repeat' split
      all_goals
        simp only [Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.writeReg,
          Arm64.State.setPC, Arm64.State.setStatus, Arm64.State.setPState]
        repeat' split
        all_goals exact read
  · cases op <;> simp only [extraScalar, Bool.false_eq_true] at extra
    all_goals
      simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry, Arm64.execDataProc3, Arm64.execCondSelect]
      repeat' split
      all_goals
        simp only [Arm64.State.advancePC, Arm64.State.writeReg64, Arm64.State.writeReg,
          Arm64.State.setPC, Arm64.State.setStatus, Arm64.State.setPState]
        repeat' split
        all_goals exact read

theorem LinkedExecution.readable {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep allowed => exact local_readable _ allowed _ p n read
    | call => exact read

end Crypto.BlsFp12Mul.ARM64
