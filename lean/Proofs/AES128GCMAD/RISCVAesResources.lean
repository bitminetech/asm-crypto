import Proofs.AES128GCMAD.RISCVSailPath
import Proofs.AES128GCMAD.RISCVResources
import Proofs.AES128CTR.RISCV64CtrRegions

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.AES128GCMAE.RISCV64 (SailPath scheduled_aes_path)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree ChunkCodePlacement)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm within_scope ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.AES128CTR.RISCV64 (Op CtrRoutine CtrNativeRun CodeExecutable CtrCodeLoaded CtrLiteralsLoaded
  ctr_certificates scheduled_transfer_preserves_system)
open Crypto.Keccak256 (byteLength)

theorem Serial.keeps_read {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Serial base s events out) (p : Addr) (n : Nat) (readable : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  induction run with
  | nil => exact readable
  | @step s out op off tail _ _ _ _ _ _ ih => exact ih (op.keeps_read s p n readable)

theorem Serial.keeps_write {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Serial base s events out) (p : Addr) (n : Nat) (writable : s.mem.canWrite p n = true) :
    out.mem.canWrite p n = true := by
  rw [Arm64.Memory.canWrite, allPerm_eq_of_perm run.keeps_permission]
  exact writable

theorem Serial.keeps_unwritable {base : Addr} {s out : CPU} {events : List (List Access)}
    (run : Serial base s events out) (p : Addr) (stable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  induction run with
  | nil => rfl
  | @step s out op off tail _ _ _ _ grant _ ih =>
    exact (ih (by rw [op.permissions]; exact stable)).trans (op.protected_cell s p grant.permitted stable)

theorem aes_aligned {base : Addr} (call : Invocation base) : (aesBase base).toNat % 2 = 0 := by
  unfold aesBase
  rw [BitVec.sub_eq_add_neg]
  exact aligned_offset _ (2 ^ 64 - 832) 2 (by decide) call.aligned (by decide)

theorem Serial.keeps_cipher {base : Addr} (call : Invocation base) {out : CPU} {events : List (List Access)}
    (run : Serial base call.cpu events out) : CtrCodeLoaded (aesBase base) out.mem := by
  refine ⟨?_, ?_⟩
  · intro r i fits
    have stable := run.keeps_unwritable _ (call.cipherCode.readOnly r i fits)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ stable)).trans (call.cipherCode.bytes r i fits)
  · intro r i fits
    rw [run.keeps_permission]
    exact call.cipherCode.readOnly r i fits

theorem Serial.keeps_constants {base : Addr} (call : Invocation base) {out : CPU} {events : List (List Access)}
    (run : Serial base call.cpu events out) : CtrLiteralsLoaded (aesBase base) out.mem := by
  refine ⟨fun i => (read8_of_cell _ (run.keeps_unwritable _ (call.constants.immutable i))).trans (call.constants.bytes i),
    fun i => by rw [run.keeps_permission]; exact call.constants.immutable i⟩

theorem aes_fetch {base : Addr} (call : Invocation base) {s : CPU}
    (placement : ∀ r : CtrRoutine, ChunkCodePlacement r.bytes (r.address (aesBase base)) s.mem) : CodeExecutable (aesBase base) s := by
  intro r
  have aligned : (r.address (aesBase base)).toNat % 2 = 0 := by
    apply aligned_offset _ r.offset 2 (by decide) (aes_aligned call)
    cases r <;> decide +kernel
  refine ⟨aligned, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i fits
  exact (allPerm_true_iff _ _ _ _).mp (placement r).executable i (by omega)

theorem aes_positive {base : Addr} (call : Invocation base) (env : Environment call) {s actual out : CPU}
    {events : List (List Access)} {m : Machine} (tick : Nat)
    (native : CtrNativeRun (aesBase base) s events out) (initial : BorrowAgreement call.scope.protected s actual)
    (code : CtrCodeLoaded (aesBase base) actual.mem)
    (placement : ∀ r : CtrRoutine, ChunkCodePlacement r.bytes (r.address (aesBase base)) actual.mem)
    (perms : ScopedPermissions call.scope s.mem) (board : ScalarBoard m) (view : StateAgrees m actual) :
    ∃ final runOut, SailPath env.schedule tick m actual events final runOut ∧
      BorrowAgreement call.scope.protected out runOut ∧ StateAgrees final runOut ∧ SystemRegistersAgree m final ∧
      (∀ group ∈ events, ∀ a ∈ group, CallAccess call.scope (memoryEvent a)) := by
  have rights := native.borrowed_accesses perms
  have inside (p : Addr) (present : Crypto.AES128CTR.RISCV64.codeBytes (aesBase base) p) : call.scope.protected p := by
    obtain ⟨r, i, fits, equality⟩ := present
    rw [equality]
    exact cipher_held call r i fits
  obtain ⟨runOut, scheduled, agreement⟩ := native.scheduled env.schedule tick initial
    (fun group found a access => within_scope (rights group found a access)) (fun r i fits => cipher_held call r i (by omega))
  obtain ⟨finished, sail, finalView, system⟩ :=
    scheduled_transfer_preserves_system scheduled code placement inside call.ram rights ctr_certificates board view
  exact ⟨finished, runOut, scheduled_aes_path sail, agreement, finalView, system, rights⟩

end Crypto.AES128GCMAD.RISCV64
