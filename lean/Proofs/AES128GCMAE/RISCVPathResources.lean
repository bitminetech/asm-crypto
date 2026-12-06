import Proofs.AES128GCMAE.RISCVNativePath
import Proofs.AES128GCMAE.RISCVExpansion

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrCodeLoaded CtrNativeRun CtrLiteralsLoaded)
open Crypto.Keccak256 (byteLength)
open AES128GHASH.RV64 (GhashOp Replay)

private theorem cipher_perms {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t r op events _ _ _ ih => exact ih.trans (op.permissions s p)

private theorem hash_perms {base : Addr} {s t : CPU} {ops : List GhashOp} {events : List (List Access)}
    (run : Replay base s ops events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | @step s t op ops events _ _ _ ih => exact ih.trans (op.permissions s p)

theorem NativePath.keeps_permission {base : Addr} {call : Invocation base} {s t : CPU} {events : List (List Access)}
    (path : NativePath call s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | done => rfl
  | wrapper run _ _ ih => exact ih.trans (run.keeps_permission p)
  | aes run _ _ _ _ ih => exact ih.trans (cipher_perms run p)
  | hash run _ _ _ _ _ ih => exact ih.trans (hash_perms run p)

private theorem wrapper_keeps_grant {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Serial base s events t) (access : Access) (allowed : access.permitted s.mem = true) :
    access.permitted t.mem = true := by
  induction run with
  | nil => exact allowed
  | @step s t op off events _ _ _ _ _ _ more => exact more (op.permitted_after s access allowed)

theorem NativePath.keeps_grant {base : Addr} {call : Invocation base} {s t : CPU} {events : List (List Access)}
    (path : NativePath call s events t) (access : Access) (allowed : access.permitted s.mem = true) :
    access.permitted t.mem = true := by
  induction path with
  | done => exact allowed
  | wrapper run _ _ ih => exact ih (wrapper_keeps_grant run access allowed)
  | aes run _ _ _ _ ih => exact ih (run.permitted_after access allowed)
  | hash run _ _ _ _ _ ih => exact ih (run.keeps_grant access allowed)

theorem NativePath.keeps_read {base : Addr} {call : Invocation base} {s t : CPU} {events : List (List Access)}
    (path : NativePath call s events t) (p : Addr) (available : s.mem.canRead p 1 = true) :
    t.mem.canRead p 1 = true := by
  have admissible : (Access.read p .byte).permitted s.mem = true := by
    simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using available
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and] using
    path.keeps_grant (.read p .byte) admissible

theorem NativePath.keeps_write {base : Addr} {call : Invocation base} {s t : CPU} {events : List (List Access)}
    (path : NativePath call s events t) (p : Addr) (available : s.mem.canWrite p 1 = true) : t.mem.canWrite p 1 = true := by
  rw [Arm64.Memory.canWrite, allPerm_eq_of_perm path.keeps_permission]
  exact available

private theorem cipher_keeps_unwritable {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events t) (p : Addr) (readonly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t r op events _ grants _ ih =>
    exact (ih (by rw [op.permissions]; exact readonly)).trans (op.protected_cell s p grants readonly)

private theorem hash_keeps_unwritable {base : Addr} {s t : CPU} {ops : List GhashOp} {events : List (List Access)}
    (run : Replay base s ops events t) (p : Addr) (readonly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    t.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s t op ops events _ grants _ ih =>
    exact (ih (by rw [op.permissions]; exact readonly)).trans (op.protected_cell s p grants readonly)

theorem NativePath.keeps_unwritable {base : Addr} {call : Invocation base} {s t : CPU} {events : List (List Access)}
    (path : NativePath call s events t) (p : Addr) (readonly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    t.mem.cells p = s.mem.cells p := by
  induction path with
  | done => rfl
  | wrapper run _ _ ih =>
    exact (ih (by rw [run.keeps_permission]; exact readonly)).trans (run.keeps_unwritable p readonly)
  | aes run _ _ _ _ ih =>
    exact (ih (by rw [cipher_perms run]; exact readonly)).trans (cipher_keeps_unwritable run p readonly)
  | hash run _ _ _ _ _ ih =>
    exact (ih (by rw [hash_perms run]; exact readonly)).trans (hash_keeps_unwritable run p readonly)

theorem NativePath.keeps_placement {base : Addr} {call : Invocation base} {s t : CPU} {events : List (List Access)}
    (path : NativePath call s events t) {addr : Addr} {src : List (Array UInt8)}
    (placement : ChunkCodePlacement src addr s.mem) : ChunkCodePlacement src addr t.mem := by
  have same := allPerm_eq_of_perm path.keeps_permission (·.x) addr (byteLength src + 2)
  exact ⟨placement.window, by simpa only [Arm64.Memory.canExec, same] using placement.executable, placement.packed⟩

theorem NativePath.keeps_code {base : Addr} {call : Invocation base} {s t : CPU} {events : List (List Access)}
    (path : NativePath call s events t) {addr : Addr} {src : List (Array UInt8)}
    (loaded : Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) addr src)
    (placement : ChunkCodePlacement src addr s.mem) :
    Crypto.Keccak256.CodeLoaded (fun p => UInt8.ofBitVec (t.mem.read8 p)) addr src := by
  intro i hit
  have execute := (allPerm_true_iff _ _ _ _).mp placement.executable i (by omega)
  have stable : ((s.mem.perm (addr + BitVec.ofNat 64 i)).w && !(s.mem.perm (addr + BitVec.ofNat 64 i)).x) = false := by
    simp [execute]
  exact (congrArg UInt8.ofBitVec (read8_of_cell _ (path.keeps_unwritable _ stable))).trans (loaded i hit)

theorem NativePath.keeps_cipher {base : Addr} (call : Invocation base) {t : CPU} {events : List (List Access)}
    (path : NativePath call call.cpu events t) : CtrCodeLoaded (aesBase base) t.mem := by
  refine ⟨?_, ?_⟩
  · intro r i hit
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (path.keeps_unwritable _ (call.cipherCode.readOnly r i hit)))).trans
      (call.cipherCode.bytes r i hit)
  · intro r i hit
    rw [path.keeps_permission]
    exact call.cipherCode.readOnly r i hit

end Crypto.AES128GCMAE.RISCV64
