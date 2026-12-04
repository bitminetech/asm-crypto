import Proofs.X25519Invert.ARM64Linked
import Proofs.ARM64.ImportedPermissionView

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (localInstruction local_cases extraScalar Replay)

theorem writeSized_readable (m : Arm64.Memory) (w : Arm64.MemWidth) (address value p : BitVec 64)
    (n : Nat) (read : m.canRead p n = true) : (m.writeSized w address value).canRead p n = true := by
  cases w
  all_goals simp only [Arm64.Memory.writeSized, Arm64.Memory.write16]
  all_goals first
    | exact canRead_write64 _ _ _ _ _ read
    | exact canRead_write32 _ _ _ _ _ read
    | exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ read)
    | exact canRead_write8 _ _ _ _ _ read

private theorem execStr_readable (width : Arm64.MemWidth) (register : Arm64.Reg)
    (mode : Arm64.AddrMode) (s : Arm64.State) (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    (Arm64.execStr width register mode s).mem.canRead p n = true := by
  simp only [Arm64.execStr]
  repeat' split
  all_goals simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setStatus,
    Arm64.State.writeReg64]
  all_goals first | exact read | exact writeSized_readable _ _ _ _ _ _ read

private theorem execStp_readable (width : Arm64.RegWidth) (a b : Arm64.Reg)
    (mode : Arm64.AddrMode) (s : Arm64.State) (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    (Arm64.execStp width a b mode s).mem.canRead p n = true := by
  simp only [Arm64.execStp]
  repeat' split
  all_goals simp only [Arm64.State.advancePC, Arm64.State.setMem, Arm64.State.setStatus,
    Arm64.State.writeReg64]
  all_goals first | exact read | exact writeSized_readable _ _ _ _ _ _ (writeSized_readable _ _ _ _ _ _ read)

theorem local_readable (i : Arm64.Instr) (allowed : localInstruction i = true) (s : Arm64.State)
    (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    (execute i s).mem.canRead p n = true := by
  rcases local_cases allowed with ordinary | extra
  · cases i <;> simp only [permittedInstruction, Bool.false_eq_true] at ordinary
    case str size rt addr => exact execStr_readable size rt addr s p n read
    case stp width rt1 rt2 addr => exact execStp_readable width rt1 rt2 addr s p n read
    all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp,
      Arm64.execAddSubImm, Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execBitfield,
      Arm64.execLogicalShift, Arm64.execAddSubShift, Arm64.execAddSubExt, Arm64.execDataProc1]
    all_goals repeat' split
    all_goals exact read
  · cases i <;> simp only [extraScalar, Bool.false_eq_true] at extra
    all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry,
      Arm64.execDataProc3, Arm64.execCondSelect]
    all_goals repeat' split
    all_goals exact read

theorem replay_readable {image : Arm64.Program} {s out : Arm64.State}
    {code : List Arm64.Instr} {events : List InstructionObservation}
    (trace : Replay image s code events out) (forms : code.all localInstruction = true)
    (p : BitVec 64) (n : Nat) (read : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  induction trace with
  | nil => exact read
  | @step s _ op _ _ _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at forms
    exact ih forms.2 (local_readable op forms.1 s p n read)

theorem inversion_readable {base : BitVec 64} {s out : Arm64.State} {events : List InstructionObservation}
    (trace : Invert.ARM64.LinkedReplay base s events out) (p : BitVec 64) (n : Nat)
    (read : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
  induction trace with
  | nil => exact read
  | step form running declared fetched later ih =>
    apply ih
    cases form with
    | localStep allowed => exact local_readable _ allowed _ p n read
    | call d => exact read
    | shift => rwa [Invert.ARM64.variableShift_memory]
    | skip => rwa [Invert.ARM64.skipProduct_memory]

end Crypto.X25519.Ladder.ARM64
