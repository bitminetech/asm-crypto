import Proofs.Secp256k1Sign.ARMMacBorrow
import Proofs.Secp256k1Sign.ARMInvocation

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection SameCellsOn observedAccessEvent)
open Crypto.HMACSHA256.ARM64
open PointAdd.ARM64 (fieldCode)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000

structure ProtectedCode (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (scope : BorrowScope) : Prop where
  text : ∀ p, profileEntryLinked fast (macSystem os) (base + destination os .mac) p → scope.protected p

inductive Interleaved (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → State → List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | empty {k s} : Interleaved fast os base a env k s [] s
  | parent {k s events t}
      (run : Crypto.ARM64.Linked.LinkedSchedule (program os base) env k s events t) :
    Interleaved fast os base a env k s events t
  | product {k s events t}
      (run : Crypto.ARM64.Linked.LinkedSchedule (PointMul.ARM64.imageAt (base + destination os .multiply)) env k s events t) :
    Interleaved fast os base a env k s events t
  | inverse {k s events t}
      (run : Crypto.ARM64.Linked.LinkedSchedule (PointAffine.ARM64.imageAt (base + destination os .affine)) env k s events t) :
    Interleaved fast os base a env k s events t
  | field {j k s events t}
      (run : Crypto.ARM64.Linked.LinkedSchedule (fun _ : Unit => leafImage os base j) env k s events t) :
    Interleaved fast os base a env k s events t
  | digest {k s events t}
      (run : EntryScheduled fast (macSystem os) (base + destination os .mac) env k s events t) :
    Interleaved fast os base a env k s events t
  | join {k s first u last t}
      (left : Interleaved fast os base a env k s first u)
      (right : Interleaved fast os base a env (k + first.length) u last t) :
    Interleaved fast os base a env k s (first ++ last) t

def Schedulable (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) (events : List Crypto.ARM64.Imported.InstructionObservation) (t : State) : Prop :=
  ∀ {scope : BorrowScope} (_ : ProtectedCode fast os base scope) (_ : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) (k : Nat) (initial : State) (_ : CPUProjection s = CPUProjection initial)
    (_ : SameCellsOn scope.protected s.mem initial.mem),
    ∃ out, Interleaved fast os base a env k initial events out ∧
      (CPUProjection t = CPUProjection out ∧ SameCellsOn scope.protected t.mem out.mem) ∧
      (ScopedPermissions scope t.mem) ∧
      ∀ e ∈ events, CallAccess scope (observedAccessEvent e)

variable {fast os base a ev first last} {s t u : State}

theorem Schedulable.empty : Schedulable fast os base a s [] s := by
  intro scope code grant env k initial regs cells
  exact ⟨initial,.empty,⟨regs,cells⟩,grant,by simp⟩

theorem Schedulable.join (p : Schedulable fast os base a s first u) (q : Schedulable fast os base a u last t) :
    Schedulable fast os base a s (first ++ last) t := by
  intro scope code grant env k initial regs cells
  obtain ⟨o,l,agree,pres,one⟩ := p code grant env k initial regs cells
  obtain ⟨w,f,after,res,two⟩ := q code pres env (k + first.length) o agree.1 agree.2
  refine ⟨w,.join l f,after,res,?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (one e) (two e)

theorem Schedulable.parent (p : Crypto.ARM64.Linked.LinkedExecution (program os base) s ev t) :
    Schedulable fast os base a s ev t := by
  intro scope code grant env k initial regs cells
  obtain ⟨out,run,reg,mem⟩ := p.scheduled env grant k initial regs cells
  exact ⟨out,.parent run,⟨reg,mem⟩,grant.transport p.keeps_permissions,p.borrowed_accesses grant⟩

theorem Schedulable.product (p : Crypto.ARM64.Linked.LinkedExecution (PointMul.ARM64.imageAt (base + destination os .multiply)) s ev t) :
    Schedulable fast os base a s ev t := by
  intro scope code grant env k initial regs cells
  obtain ⟨out,run,reg,mem⟩ := p.scheduled env grant k initial regs cells
  exact ⟨out,.product run,⟨reg,mem⟩,grant.transport p.keeps_permissions,p.borrowed_accesses grant⟩

theorem Schedulable.inverse (p : Crypto.ARM64.Linked.LinkedExecution (PointAffine.ARM64.imageAt (base + destination os .affine)) s ev t) :
    Schedulable fast os base a s ev t := by
  intro scope code grant env k initial regs cells
  obtain ⟨out,run,reg,mem⟩ := p.scheduled env grant k initial regs cells
  exact ⟨out,.inverse run,⟨reg,mem⟩,grant.transport p.keeps_permissions,p.borrowed_accesses grant⟩

theorem Schedulable.field {j : Fin 9} (p : Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => leafImage os base j) s ev t) :
    Schedulable fast os base a s ev t := by
  intro scope code grant env k initial regs cells
  obtain ⟨out,run,reg,mem⟩ := p.scheduled env grant k initial regs cells
  exact ⟨out,.field run,⟨reg,mem⟩,grant.transport p.keeps_permissions,p.borrowed_accesses grant⟩

theorem Schedulable.digest {fp j c o} (p : MacCore fast os base a fp j s c ev o) :
    Schedulable fast os base a (macEntry os j s) ev o.cpu := by
  intro scope code grant env k initial regs cells
  obtain ⟨out,run,reg,mem,owned⟩ := p.schedule grant code.text env k initial regs cells
  exact ⟨out,.digest run,⟨reg,mem⟩,p.scoped grant,owned⟩

end Crypto.Secp256k1.Sign.ARM64
