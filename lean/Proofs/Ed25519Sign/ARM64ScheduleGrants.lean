import Proofs.Ed25519Sign.ARM64Schedule
import Proofs.Ed25519PublicKey.ARM64LinkedGrantsCore
import Proofs.Poly1305.ARM64LinkedPermissions

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (local_keeps_read local_permissions)
open Crypto.Ed25519.PublicKey.ARM64 (linkedInstruction decoded_keepsReadable linked_keeps_permissions)

private theorem readable {i : Instr} (allowed : Crypto.ARM64.Linked.Operation i ∨ linkedInstruction i = true)
    (s : State) (p : BitVec 64) (old : s.mem.canRead p 1 = true) :
    (execute i s).mem.canRead p 1 = true := by
  rcases allowed with op | linked
  · cases op with
    | localStep form => exact local_keeps_read i form s p 1 old
    | call d => exact old
    | pure effect => rw [effect.keepsMemory]; exact old
  · exact decoded_keepsReadable [i] s p 1 (by simpa using linked) old

private theorem permission {i : Instr} (allowed : Crypto.ARM64.Linked.Operation i ∨ linkedInstruction i = true)
    (s : State) (p : BitVec 64) : (execute i s).mem.perm p = s.mem.perm p := by
  rcases allowed with op | linked
  · cases op with
    | localStep form => exact local_permissions i form s p
    | call d => rfl
    | pure effect => rw [effect.keepsMemory]
  · exact linked_keeps_permissions linked s p

theorem Schedule.keepsGrants {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before after events} (path : Schedule env tick before events after) (p : BitVec 64)
    (held : scope.protected p) :
    after.cpu.mem.perm p = before.cpu.mem.perm p ∧
    (before.cpu.mem.canRead p 1 = true → after.cpu.mem.canRead p 1 = true) := by
  induction path with
  | done => exact ⟨rfl, id⟩
  | @step now s out image i events allowed live fetched globals rights safe tail ih =>
    let ready := env.advance now s.cpu
    have cell : ready.mem.cells p = s.cpu.mem.cells p := (env.cells now s.cpu trivial p held).symm
    have perm : ready.mem.perm p = s.cpu.mem.perm p := by simp only [Memory.perm, cell]
    have read : ready.mem.canRead p 1 = s.cpu.mem.canRead p 1 := by
      apply canRead_cells_eq
      intro j bound
      have zero : j = 0 := by omega
      subst j
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using cell
    exact ⟨(ih.1.trans (permission allowed ready p)).trans perm,
      fun old => ih.2 (readable allowed ready p (read.trans old))⟩

theorem Schedule.keepsWrite {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before after events} (path : Schedule env tick before events after) (p : BitVec 64)
    (owned : scope.protected p) :
    after.cpu.mem.canWrite p 1 = before.cpu.mem.canWrite p 1 := by
  simp only [Memory.canWrite, Memory.allPerm, (path.keepsGrants p owned).1]

theorem Schedule.keepsStack {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before after events} (path : Schedule env tick before events after) (root : BitVec 64)
    (owned : ∀ p, (localFrame root).Contains p → scope.protected p) (stack : HashStack root before.cpu.mem) :
    HashStack root after.cpu.mem :=
  ⟨stack.space, stack.aligned, fun p hit => (path.keepsGrants p (owned p hit)).2 (stack.readable p hit),
    fun p hit => (path.keepsWrite p (owned p hit)).trans (stack.writable p hit)⟩

#print axioms Schedule.keepsGrants
#print axioms Schedule.keepsStack

end Crypto.Ed25519.Sign.ARM64
