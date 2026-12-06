import Proofs.AES128GCMAD.RISCVAesResources
import Proofs.AES128GHASH.RISCV64.CallScope

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.Baseline
open Crypto.AES128GCMAE.RISCV64 (SailPath scheduled_hash_path)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree ChunkCodePlacement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope permitted_access_borrow)
open Crypto.ARM64.Imported (read8_of_cell canExec_cells_eq)
open Crypto.AES128CTR.RISCV64 (CtrRoutine CtrNativeRun CtrCodeLoaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open AES128GHASH.RV64 (GhashOp Replay imageBytes)

inductive NativePath {base : Addr} (call : Invocation base) : CPU → List (List Access) → CPU → Prop where
  | done (s : CPU) : NativePath call s [] s
  | wrapper {s mid out : CPU} {head tail : List (List Access)}
      (run : Serial base s head mid) (perms : ScopedPermissions call.scope s.mem)
      (next : NativePath call mid tail out) : NativePath call s (head ++ tail) out
  | aes {s mid out : CPU} {head tail : List (List Access)}
      (run : CtrNativeRun (aesBase base) s head mid) (perms : ScopedPermissions call.scope s.mem)
      (code : CtrCodeLoaded (aesBase base) s.mem)
      (place : ∀ r : CtrRoutine, ChunkCodePlacement r.bytes (r.address (aesBase base)) s.mem)
      (next : NativePath call mid tail out) : NativePath call s (head ++ tail) out
  | hash {s mid out : CPU} {ops : List GhashOp} {head tail : List (List Access)}
      (run : Replay (hashBase base) s ops head mid) (perms : ScopedPermissions call.scope s.mem)
      (code : AES128GHASH.RV64.loaded (hashBase base) s)
      (fetch : CodeGrants imageBytes (hashBase base) s)
      (place : ChunkCodePlacement imageBytes (hashBase base) s.mem)
      (next : NativePath call mid tail out) : NativePath call s (head ++ tail) out

theorem NativePath.append {base : Addr} {call : Invocation base} {s t out : CPU} {front back : List (List Access)}
    (earlier : NativePath call s front t) (later : NativePath call t back out) : NativePath call s (front ++ back) out := by
  induction earlier with
  | done => exact later
  | wrapper run perms _ ih => rw [List.append_assoc]; exact .wrapper run perms (ih later)
  | aes run perms code place _ ih => rw [List.append_assoc]; exact .aes run perms code place (ih later)
  | hash run perms code fetch place _ ih => rw [List.append_assoc]; exact .hash run perms code fetch place (ih later)

theorem NativePath.borrowed_accesses {base : Addr} {call : Invocation base} {s out : CPU} {events : List (List Access)}
    (run : NativePath call s events out) : ∀ e ∈ events, ∀ a ∈ e, CallAccess call.scope (memoryEvent a) := by
  induction run with
  | done => simp
  | wrapper ran perms _ ih =>
    intro e seen
    exact (List.mem_append.mp seen).elim (fun before => ran.borrowed_accesses perms e before) (ih e)
  | aes ran perms _ _ _ ih =>
    intro e seen
    exact (List.mem_append.mp seen).elim (fun before => ran.borrowed_accesses perms e before) (ih e)
  | hash ran perms _ _ _ _ ih =>
    intro e seen
    exact (List.mem_append.mp seen).elim (fun before => ran.borrowed_accesses perms e before) (ih e)

private theorem cipher_agrees {base : Addr} (call : Invocation base) {a b : CPU}
    (same : BorrowAgreement call.scope.protected a b) (code : CtrCodeLoaded (aesBase base) a.mem)
    (place : ∀ r : CtrRoutine, ChunkCodePlacement r.bytes (r.address (aesBase base)) a.mem) :
    CtrCodeLoaded (aesBase base) b.mem ∧ ∀ r : CtrRoutine, ChunkCodePlacement r.bytes (r.address (aesBase base)) b.mem := by
  have bytes (r : CtrRoutine) (i : Nat) (fit : i < byteLength r.bytes + 2) :=
    same.memory _ (cipher_held call r i fit)
  refine ⟨⟨?_, ?_⟩, fun r => ⟨(place r).window, ?_, (place r).packed⟩⟩
  · intro r i fits
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (bytes r i (by omega)).symm)).trans (code.bytes r i fits)
  · intro r i fits
    unfold Arm64.Memory.perm
    rw [← bytes r i (by omega)]
    exact code.readOnly r i fits
  · exact (canExec_cells_eq _ _ _ _ (bytes r)).symm.trans (place r).executable

set_option maxRecDepth 11000 in
theorem NativePath.sail {base : Addr} {call : Invocation base} (env : Environment call)
    {s target out : CPU} {events : List (List Access)} {m : Machine} (tick : Nat)
    (run : NativePath call s events out) (same : BorrowAgreement call.scope.protected s target)
    (board : ScalarBoard m) (view : StateAgrees m target) :
    ∃ final output, SailPath env.schedule tick m target events final output ∧
      BorrowAgreement call.scope.protected out output ∧ StateAgrees final output ∧ SystemRegistersAgree m final := by
  induction run generalizing tick target m with
  | done s => exact ⟨m, target, .done _ _ _, same, view, fun _ _ => rfl⟩
  | wrapper ran perms _ ih =>
    obtain ⟨mid, sched, agree⟩ := ran.scheduled env.schedule (wrapper_held call)
      (fun e seen a actual => within_scope (ran.borrowed_accesses perms e seen a actual)) tick target same
    obtain ⟨middle, before, related, system⟩ := sched.sail_path board view
    obtain ⟨final, output, after, agrees, holds, stable⟩ := ih (tick + _ ) agree (board.of_system system) related
    exact ⟨final, output, before.append after, agrees, holds, system.trans stable⟩
  | aes ran perms code place _ ih =>
    obtain ⟨actualCode, actualPlace⟩ := cipher_agrees call same code place
    obtain ⟨middle, mid, before, agree, related, system, _⟩ :=
      aes_positive call env tick ran same actualCode actualPlace perms board view
    obtain ⟨final, output, after, agrees, holds, stable⟩ := ih (tick + _) agree (board.of_system system) related
    exact ⟨final, output, before.append after, agrees, holds, system.trans stable⟩
  | hash ran perms code fetch place _ ih =>
    obtain ⟨middle, mid, native, related, system, agree⟩ :=
      ran.scheduled_sail env.schedule perms code fetch place call.ram tick target same board view
    have before := scheduled_hash_path native
    obtain ⟨final, output, after, agrees, holds, stable⟩ := ih (tick + _) agree (board.of_system system) related
    exact ⟨final, output, before.append after, agrees, holds, system.trans stable⟩

end Crypto.AES128GCMAD.RISCV64
