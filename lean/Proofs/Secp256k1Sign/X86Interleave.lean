import Proofs.Secp256k1Sign.X86MacBorrow
import Proofs.Secp256k1Sign.X86Invocation

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.Baseline (BorrowScope Authority CallAccess KeepsBorrowed)
open X86 Crypto.X86_64
open Crypto.HMACSHA256.X86_64
open PointAdd.X86_64 (fieldCode fieldImage)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000

structure ProtectedCode (os : SignImage.X86_64.System) (base : BitVec 64) (scope : BorrowScope) : Prop where
  parent : ∀ f, ∀ k < byteLength ((family os base).bytes f),
    scope.protected ((family os base).address f + BitVec.ofNat 64 k)
  product : ∀ f, ∀ k < byteLength ((PointMul.X86_64.family (base + destination os .multiply)).bytes f),
    scope.protected ((PointMul.X86_64.family (base + destination os .multiply)).address f + BitVec.ofNat 64 k)
  inverse : ∀ f, ∀ k < byteLength ((PointAffine.X86_64.family (base + destination os .affine)).bytes f),
    scope.protected ((PointAffine.X86_64.family (base + destination os .affine)).address f + BitVec.ofNat 64 k)
  field : ∀ (j : Fin 9), ∀ k < byteLength (fieldImage (fieldKind j)),
    scope.protected (base + destination os (operation (scalarSite j)) + BitVec.ofNat 64 k)

inductive Interleaved (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Crypto.X86_64.Event → Cpu → Prop where
  | empty {k s} : Interleaved fast os base a env k s [] s
  | parent {k s events t}
      (run : Crypto.X86_64.Linked.LinkedSchedule (family os base) a env k s events t) :
    Interleaved fast os base a env k s events t
  | product {k s events t}
      (run : Crypto.X86_64.Linked.LinkedSchedule (PointMul.X86_64.family (base + destination os .multiply)) a env k s events t) :
    Interleaved fast os base a env k s events t
  | inverse {k s events t}
      (run : Crypto.X86_64.Linked.LinkedSchedule (PointAffine.X86_64.family (base + destination os .affine)) a env k s events t) :
    Interleaved fast os base a env k s events t
  | field {j k s events t}
      (run : Crypto.X86_64.LocalReplay.ScheduledExecution (fieldImage (fieldKind j)) (base + destination os (operation (scalarSite j))) a env k s events t) :
    Interleaved fast os base a env k s events t
  | digest {k s events t}
      (run : DigestScheduled fast (macSystem os) (base + destination os .mac) 56 200 a env k s events t) :
    Interleaved fast os base a env k s events t
  | join {k s first u last t}
      (left : Interleaved fast os base a env k s first u)
      (right : Interleaved fast os base a env (k + first.length) u last t) :
    Interleaved fast os base a env k s (first ++ last) t

def Schedulable (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (events : List Crypto.X86_64.Event) (t : Cpu) : Prop :=
  ∀ {scope : BorrowScope} (_ : ProtectedCode os base scope) (_ : ScopedAuthority scope a)
    (env : Environment scope) (k : Nat) (m : Mem) (_ : KeepsBorrowed scope s.mem.read m.read),
    ∃ out, Interleaved fast os base a env k {s with mem := m} events {t with mem := out} ∧
      (KeepsBorrowed scope t.mem.read out.read) ∧
      (FinishSHAPlatform t = FinishSHAPlatform s) ∧
      ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)

variable {fast os base a ev first last} {s t u : Cpu}

theorem Schedulable.empty : Schedulable fast os base a s [] s := by
  intro scope code grant env k m same
  exact ⟨m,.empty,same,rfl,by simp⟩

theorem Schedulable.join (p : Schedulable fast os base a s first u) (q : Schedulable fast os base a u last t) :
    Schedulable fast os base a s (first ++ last) t := by
  intro scope code grant env k m same
  obtain ⟨o,l,agree,pres,one⟩ := p code grant env k m same
  obtain ⟨w,f,after,res,two⟩ := q code grant env (k + first.length) o agree
  refine ⟨w,.join l f,after,res.trans pres,?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (one e) (two e)

theorem Schedulable.parent (p : Crypto.X86_64.Linked.LinkedReplay (family os base) a s ev t) :
    Schedulable fast os base a s ev t := by
  intro scope code grant env k m same
  obtain ⟨out,run,mem⟩ := p.scheduled env grant code.parent k m same
  exact ⟨out,.parent run,mem,platformSame p.keeps_platform,p.borrowed_accesses grant⟩

theorem Schedulable.product (p : Crypto.X86_64.Linked.LinkedReplay (PointMul.X86_64.family (base + destination os .multiply)) a s ev t) :
    Schedulable fast os base a s ev t := by
  intro scope code grant env k m same
  obtain ⟨out,run,mem⟩ := p.scheduled env grant code.product k m same
  exact ⟨out,.product run,mem,platformSame p.keeps_platform,p.borrowed_accesses grant⟩

theorem Schedulable.inverse (p : Crypto.X86_64.Linked.LinkedReplay (PointAffine.X86_64.family (base + destination os .affine)) a s ev t) :
    Schedulable fast os base a s ev t := by
  intro scope code grant env k m same
  obtain ⟨out,run,mem⟩ := p.scheduled env grant code.inverse k m same
  exact ⟨out,.inverse run,mem,platformSame p.keeps_platform,p.borrowed_accesses grant⟩

theorem Schedulable.field {j : Fin 9} (p : Crypto.X86_64.LocalReplay.Replay (fieldImage (fieldKind j)) (base + destination os (operation (scalarSite j))) a s (fieldCode (fieldKind j)) ev t) :
    Schedulable fast os base a s ev t := by
  intro scope code grant env k m same
  obtain ⟨out,run,mem⟩ := p.scheduled env grant (code.field j) k m same
  exact ⟨out,.field run,mem,platformSame p.platform,p.borrowed_accesses grant⟩

theorem Schedulable.digest {j c o} (p : MacCore fast os base a j s c ev o) :
    Schedulable fast os base a (macEntry os j s) ev o := by
  intro scope code grant env k m same
  obtain ⟨out,run,owned,mem,platform⟩ := p.schedule grant env k m same
  exact ⟨out,.digest run,mem,platform,owned⟩

end Crypto.Secp256k1.Sign.X86_64
