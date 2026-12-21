import Proofs.KzgVerifyBlobKzgProofBatch.RISCVNativeFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

open Initialize (Setup Early Launch Route first Columns)
variable {child : Extension ctx} {l : Caller.Layout} {v : Input}
attribute [local irreducible] first

open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private theorem execPrefix {m : Arm64.Memory} {base : Addr} {n k : Nat}
    (exec : m.canExec base n = true) (le : k ≤ n) : m.canExec base k = true := by
  unfold Arm64.Memory.canExec at *
  induction k generalizing base n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Arm64.Memory.allPerm,Bool.and_eq_true] at exec ⊢
      exact ⟨exec.1,ih exec.2 (Nat.le_of_succ_le_succ le)⟩

private theorem prefixSize {p : Placement} (placed : p ∈ riscvShaCalls) :
    byteLength Crypto.KzgVerifyImpl.Image.riscvInstructions + 2 ≤ byteLength (Calls.bytes p) + 2 := by
  simp only [riscvShaCalls,List.mem_cons,List.not_mem_nil,or_false] at placed
  rcases placed with rfl | rfl <;> decide +kernel

structure Memory (ctx : Context) (s : CPU) : Prop where
  perm : ScopedPermissions ctx.parent s.mem
  assigned : ∀ p flags, s.mem.perm p = some flags →
    ctx.parent.protected p ∧ (flags.w = true → ctx.parent.exclusive p)
  fetch : s.mem.canExec ctx.base (byteLength (Calls.bytes ctx.profile) + 2) = true

theorem Memory.rights (h : Memory ctx s) (start : Setup ctx l v s) : Rights ctx s :=
  ⟨⟨h.perm,h.assigned,execPrefix h.fetch (prefixSize start.rights.profile)⟩,
    start.rights.profile,⟨start.rights.code.bytes,h.fetch⟩⟩

structure Rejected (ctx : Context) (child : Extension ctx) (l : Caller.Layout) (v : Input)
    (s : CPU) (ops : Events) (t : CPU) : Prop where
  result : Early ctx l v s ops t
  flow : Flow ctx child s (nativeEvents ops) t

structure Ready (ctx : Context) (child : Extension ctx) (l : Caller.Layout) (v : Input)
    (s : CPU) (ops : Events) : Prop where
  launched : Launch ctx l v s
  columns : Columns l v (first s)
  path : Route ctx v s ops
  flow : Flow ctx child s (nativeEvents ops) (first s)

theorem screen (a : Setup ctx l v s) (b : Setup ctx l v t)
    (left : Memory ctx s) (right : Memory ctx t)
    (stack : s.reg 2 = t.reg 2) :
    (∃ ops u z, Rejected ctx child l v s ops u ∧ Rejected ctx child l v t ops z) ∨
    (∃ ops, Ready ctx child l v s ops ∧ Ready ctx child l v t ops) := by
  have firstRights := left.rights a
  have secondRights := right.rights b
  rcases a.pair b stack with ⟨xs,i,j,p,q⟩ | ⟨i,j,m,n,xs,p,q⟩
  · exact .inl ⟨xs,i,j,⟨p,.wrapper firstRights p.run.path⟩,⟨q,.wrapper secondRights q.run.path⟩⟩
  · exact .inr ⟨xs,⟨i,m,p,.wrapper firstRights p.1⟩,⟨j,n,q,.wrapper secondRights q.1⟩⟩

#print axioms Memory.rights
#print axioms screen
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
