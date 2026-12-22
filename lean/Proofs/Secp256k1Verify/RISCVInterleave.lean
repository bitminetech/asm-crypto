import Proofs.Secp256k1Verify.RISCVPath

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Crypto.RISCV64 (CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.HMACSHA256.RISCV64
open PointAdd.RISCV64 (fieldCode fieldImage)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000

structure ProtectedCode (base : BitVec 64) (scope : BorrowScope) : Prop where
  parent : ∀ f, ∀ k < byteLength ((program base).bytes f),
    scope.protected ((program base).address f + BitVec.ofNat 64 k)
  product : ∀ f, ∀ k < byteLength ((PointMul.RISCV64.imagesAt (base + destination .multiply)).bytes f),
    scope.protected ((PointMul.RISCV64.imagesAt (base + destination .multiply)).address f + BitVec.ofNat 64 k)
  lift : ∀ f, ∀ k < byteLength ((LiftX.RISCV64.imagesAt (liftBase base)).bytes f),
    scope.protected ((LiftX.RISCV64.imagesAt (liftBase base)).address f + BitVec.ofNat 64 k)
  inverse : ∀ f, ∀ k < byteLength ((PointAffine.RISCV64.imagesAt (base + destination .affine)).bytes f),
    scope.protected ((PointAffine.RISCV64.imagesAt (base + destination .affine)).address f + BitVec.ofNat 64 k)
  field : ∀ (j : Fin 8), (∃ b, (scalarAt j).right = some b) → ∀ k < byteLength (fieldImage (fieldKind j)),
    scope.protected (base + destination (operation (scalarSite j)) + BitVec.ofNat 64 k)

inductive Interleaved (base : BitVec 64) {scope : BorrowScope} (env : MemorySchedule scope.protected) :
    Nat → CPU → List (List Crypto.RISCV64.Access) → CPU → Prop where
  | empty {k s} : Interleaved base env k s [] s
  | parent {k s events t}
      (run : Crypto.RISCV64.Linked.Scheduled (program base) env k s events t) :
    Interleaved base env k s events t
  | product {k s events t}
      (run : Crypto.RISCV64.Linked.Scheduled (PointMul.RISCV64.imagesAt (base + destination .multiply)) env k s events t) :
    Interleaved base env k s events t
  | lift {k s events t}
      (run : Crypto.RISCV64.Linked.Scheduled (LiftX.RISCV64.imagesAt (liftBase base)) env k s events t) :
    Interleaved base env k s events t
  | inverse {k s events t}
      (run : Crypto.RISCV64.Linked.Scheduled (PointAffine.RISCV64.imagesAt (base + destination .affine)) env k s events t) :
    Interleaved base env k s events t
  | field {j k s events t} (active : ∃ b, (scalarAt j).right = some b)
      (run : Crypto.P256.ModAdd.RISCV64.Linked.Scheduled (fieldImage (fieldKind j)) (base + destination (operation (scalarSite j))) env k s events t) :
    Interleaved base env k s events t
  | join {k s first u last t}
      (left : Interleaved base env k s first u)
      (right : Interleaved base env (k + first.length) u last t) :
    Interleaved base env k s (first ++ last) t

def Schedulable (base : BitVec 64) (s : CPU) (events : List (List Crypto.RISCV64.Access)) (t : CPU) : Prop :=
  ∀ {scope : BorrowScope} (_ : ProtectedCode base scope) (_ : ScopedPermissions scope s.mem)
    (env : MemorySchedule scope.protected) (k : Nat) {initial : CPU} (_ : BorrowAgreement scope.protected s initial),
    ∃ out, Interleaved base env k initial events out ∧
      (BorrowAgreement scope.protected t out) ∧
      (ScopedPermissions scope t.mem) ∧
      ∀ e ∈ events, ∀ b ∈ e, CallAccess scope (memoryEvent b)

variable {base ev first last} {s t u : CPU}

theorem Schedulable.empty : Schedulable base s [] s := by
  intro scope code grant env k initial same
  exact ⟨initial,.empty,same,grant,by simp⟩

theorem Schedulable.join (p : Schedulable base s first u) (q : Schedulable base u last t) :
    Schedulable base s (first ++ last) t := by
  intro scope code grant env k initial same
  obtain ⟨o,l,agree,pres,one⟩ := p code grant env k same
  obtain ⟨w,f,after,res,two⟩ := q code pres env (k + first.length) agree
  refine ⟨w,.join l f,after,res,?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (one e) (two e)

theorem Schedulable.parent (p : Crypto.RISCV64.Linked.Replay (program base) s ev t) :
    Schedulable base s ev t := by
  intro scope code grant env k initial same
  have owned := p.borrowed_accesses grant
  obtain ⟨out,run,mem⟩ := p.scheduled env k same
    (fun e he b hb => within_scope (owned e he b hb)) code.parent
  exact ⟨out,.parent run,mem,grant.preserved p.keeps_permissions,owned⟩

theorem Schedulable.product (p : Crypto.RISCV64.Linked.Replay (PointMul.RISCV64.imagesAt (base + destination .multiply)) s ev t) :
    Schedulable base s ev t := by
  intro scope code grant env k initial same
  have owned := p.borrowed_accesses grant
  obtain ⟨out,run,mem⟩ := p.scheduled env k same
    (fun e he b hb => within_scope (owned e he b hb)) code.product
  exact ⟨out,.product run,mem,grant.preserved p.keeps_permissions,owned⟩

theorem Schedulable.lift (p : Crypto.RISCV64.Linked.Replay (LiftX.RISCV64.imagesAt (liftBase base)) s ev t) :
    Schedulable base s ev t := by
  intro scope code grant env k initial same
  have owned := p.borrowed_accesses grant
  obtain ⟨out,run,mem⟩ := p.scheduled env k same
    (fun e he b hb => within_scope (owned e he b hb)) code.lift
  exact ⟨out,.lift run,mem,grant.preserved p.keeps_permissions,owned⟩

theorem Schedulable.inverse (p : Crypto.RISCV64.Linked.Replay (PointAffine.RISCV64.imagesAt (base + destination .affine)) s ev t) :
    Schedulable base s ev t := by
  intro scope code grant env k initial same
  have owned := p.borrowed_accesses grant
  obtain ⟨out,run,mem⟩ := p.scheduled env k same
    (fun e he b hb => within_scope (owned e he b hb)) code.inverse
  exact ⟨out,.inverse run,mem,grant.preserved p.keeps_permissions,owned⟩

private theorem field_permissions {bytes addr}
    (p : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes addr s ev t) :
    ∀ q, t.mem.perm q = s.mem.perm q := by
  induction p with
  | nil => exact fun _ => rfl
  | @step s t op events _ _ _ ih => exact fun q => (ih q).trans (op.permissions s q)

theorem Schedulable.field {j : Fin 8} {b} (active : (scalarAt j).right = some b) (p : Crypto.P256.ModAdd.RISCV64.Linked.Replay (fieldImage (fieldKind j)) (base + destination (operation (scalarSite j))) s ev t) :
    Schedulable base s ev t := by
  intro scope code grant env k initial same
  have owned := p.borrowed_accesses grant
  obtain ⟨out,run,mem⟩ := p.scheduled env k same
    (fun e he b hb => within_scope (owned e he b hb)) (code.field j ⟨b,active⟩)
  exact ⟨out,.field ⟨b,active⟩ run,mem,grant.preserved (field_permissions p),owned⟩

end Crypto.Secp256k1.Verify.RISCV64
