import Proofs.Secp256k1Decompress.ARMSaved
import Proofs.P256PointLoad.ARMBorrow

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.Secp256k1.ModPow.ARM64 (readable_block writable_block)
namespace Access

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.Poly1305.ARM64 (localInstruction extraScalar)
open Crypto.ChaCha20.ARM64 (execute)

private theorem write_preserves_read (m : Arm64.Memory) (size : Arm64.MemWidth) (a w p : BitVec 64) (n : Nat)
    (allowed : m.canRead p n = true) : (m.writeSized size a w).canRead p n = true := by
  cases size
  case B8 => exact canRead_write8 _ _ _ _ _ allowed
  case H16 =>
    unfold Arm64.Memory.writeSized Arm64.Memory.write16
    exact canRead_write8 _ _ _ _ _ (canRead_write8 _ _ _ _ _ allowed)
  case W32 => exact canRead_write32 _ _ _ _ _ allowed
  case X64 => exact canRead_write64 _ _ _ _ _ allowed

private theorem local_can_read (s : State) (i : Instr) (allowed : localInstruction i = true)
    (p : BitVec 64) (n : Nat) (old : s.mem.canRead p n = true) : (execute i s).mem.canRead p n = true := by
  cases i <;> simp only [localInstruction, permittedInstruction, extraScalar, Bool.or_self, Bool.false_eq_true] at allowed
  case str size src address =>
    simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
    repeat' split
    all_goals simp only [mem_advance, locality_mem_writeReg64, locality_mem_status, locality_mem_setMem]
    all_goals first | exact old | exact write_preserves_read _ _ _ _ _ _ old
  case stp width r₁ r₂ address =>
    cases width <;> simp only [execute, Arm64.execInstWithSvc, Arm64.execStp]
    all_goals repeat' split
    all_goals simp only [mem_advance, locality_mem_writeReg64, locality_mem_status, locality_mem_setMem]
    all_goals first | exact old | exact write_preserves_read _ _ _ _ _ _ (write_preserves_read _ _ _ _ _ _ old)
  all_goals simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execLdp, Arm64.execAddSubImm,
    Arm64.execLogicalImm, Arm64.execMoveWide, Arm64.execBitfield, Arm64.execLogicalShift,
    Arm64.execAddSubShift, Arm64.execAddSubExt, Arm64.execDataProc1, Arm64.execAddSubCarry,
    Arm64.execDataProc3, Arm64.execCondSelect]
  all_goals repeat' split
  all_goals exact old

private theorem keeps_readable {Image : Type} {images : Image → Arm64.Program} {s t : State}
    {events : List InstructionObservation} (path : LinkedExecution images s events t)
    (p : BitVec 64) (n : Nat) (old : s.mem.canRead p n = true) : t.mem.canRead p n = true := by
  induction path with
  | nil => exact old
  | @step before out op image trace allowed live site fetched tail ih =>
    apply ih
    cases allowed with
    | localStep ok => exact local_can_read _ _ ok p n old
    | call => exact old
    | pure effect => rw [effect.keepsMemory]; exact old

private theorem keeps_writable {Image : Type} {images : Image → Arm64.Program} {s t : State}
    {events : List InstructionObservation} (path : LinkedExecution images s events t)
    (p : BitVec 64) (n : Nat) : t.mem.canWrite p n = s.mem.canWrite p n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.allPerm, path.keeps_permissions p, ih (p + 1#64)]

end Access

theorem retains_readable {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (imagesAt base) s events t) (r : Region) (before : Readable s.mem r) :
    Readable t.mem r := by
  exact ⟨before.valid, fun p inside =>
    Access.keeps_readable run p 1 (before.read p inside)⟩

theorem retains_writable {base : BitVec 64} {s t : State} {events}
    (run : LinkedExecution (imagesAt base) s events t) (r : Region) (before : Writable s.mem r) :
    Writable t.mem r := by
  exact ⟨before.valid, fun p inside =>
    (Access.keeps_writable run p 1).trans (before.write p inside)⟩

end Crypto.Secp256k1.Decompress.ARM64
