import Proofs.Secp256k1Verify.ARMPath

namespace Crypto.Secp256k1.Verify.ARM64
open Crypto.Baseline (BorrowScope Authority CallAccess)
open Arm64 (State)
open Crypto.ARM64.Imported (BorrowEnvironment CPUProjection SameCellsOn observedAccessEvent)
open Crypto.HMACSHA256.ARM64
open PointAdd.ARM64 (fieldCode)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 26000
set_option maxHeartbeats 3800000

inductive Interleaved (base : BitVec 64) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → State → List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | empty {k s} : Interleaved base env k s [] s
  | parent {k s events t}
      (run : Crypto.ARM64.Linked.LinkedSchedule (program base) env k s events t) :
    Interleaved base env k s events t
  | product {k s events t}
      (run : Crypto.ARM64.Linked.LinkedSchedule (PointMul.ARM64.imageAt (base + destination .multiply)) env k s events t) :
    Interleaved base env k s events t
  | lift {k s events t}
      (run : Crypto.ARM64.Linked.LinkedSchedule (LiftX.ARM64.imageAt (liftBase base)) env k s events t) :
    Interleaved base env k s events t
  | combine {k s events t}
      (run : Crypto.ARM64.Linked.LinkedSchedule (PointAdd.ARM64.imageAt (PointMul.ARM64.addBase (base + destination .multiply))) env k s events t) :
    Interleaved base env k s events t
  | inverse {k s events t}
      (run : Crypto.ARM64.Linked.LinkedSchedule (PointAffine.ARM64.imageAt (base + destination .affine)) env k s events t) :
    Interleaved base env k s events t
  | field {j k s events t}
      (run : Crypto.ARM64.Linked.LinkedSchedule (fun _ : Unit => leafImage base j) env k s events t) :
    Interleaved base env k s events t
  | join {k s first u last t}
      (left : Interleaved base env k s first u)
      (right : Interleaved base env (k + first.length) u last t) :
    Interleaved base env k s (first ++ last) t

def Schedulable (base : BitVec 64) (s : State) (events : List Crypto.ARM64.Imported.InstructionObservation) (t : State) : Prop :=
  ∀ {scope : BorrowScope} (_ : ScopedPermissions scope s.mem)
    (env : BorrowEnvironment scope (fun _ => True)) (k : Nat) (initial : State) (_ : CPUProjection s = CPUProjection initial)
    (_ : SameCellsOn scope.protected s.mem initial.mem),
    ∃ out, Interleaved base env k initial events out ∧
      (CPUProjection t = CPUProjection out ∧ SameCellsOn scope.protected t.mem out.mem) ∧
      (ScopedPermissions scope t.mem) ∧
      ∀ e ∈ events, CallAccess scope (observedAccessEvent e)

variable {base ev first last} {s t u : State}

theorem Schedulable.empty : Schedulable base s [] s := by
  intro scope grant env k initial regs cells
  exact ⟨initial,.empty,⟨regs,cells⟩,grant,by simp⟩

theorem Schedulable.join (p : Schedulable base s first u) (q : Schedulable base u last t) :
    Schedulable base s (first ++ last) t := by
  intro scope grant env k initial regs cells
  obtain ⟨o,l,agree,pres,one⟩ := p grant env k initial regs cells
  obtain ⟨w,f,after,res,two⟩ := q pres env (k + first.length) o agree.1 agree.2
  refine ⟨w,.join l f,after,res,?_⟩
  intro e he
  exact (List.mem_append.mp he).elim (one e) (two e)

theorem Schedulable.parent (p : Crypto.ARM64.Linked.LinkedExecution (program base) s ev t) :
    Schedulable base s ev t := by
  intro scope grant env k initial regs cells
  obtain ⟨out,run,reg,mem⟩ := p.scheduled env grant k initial regs cells
  exact ⟨out,.parent run,⟨reg,mem⟩,grant.transport p.keeps_permissions,p.borrowed_accesses grant⟩

theorem Schedulable.product (p : Crypto.ARM64.Linked.LinkedExecution (PointMul.ARM64.imageAt (base + destination .multiply)) s ev t) :
    Schedulable base s ev t := by
  intro scope grant env k initial regs cells
  obtain ⟨out,run,reg,mem⟩ := p.scheduled env grant k initial regs cells
  exact ⟨out,.product run,⟨reg,mem⟩,grant.transport p.keeps_permissions,p.borrowed_accesses grant⟩

theorem Schedulable.lift (p : Crypto.ARM64.Linked.LinkedExecution (LiftX.ARM64.imageAt (liftBase base)) s ev t) :
    Schedulable base s ev t := by
  intro scope grant env k initial regs cells
  obtain ⟨out,run,reg,mem⟩ := p.scheduled env grant k initial regs cells
  exact ⟨out,.lift run,⟨reg,mem⟩,grant.transport p.keeps_permissions,p.borrowed_accesses grant⟩

theorem Schedulable.combine (p : Crypto.ARM64.Linked.LinkedExecution (PointAdd.ARM64.imageAt (PointMul.ARM64.addBase (base + destination .multiply))) s ev t) :
    Schedulable base s ev t := by
  intro scope grant env k initial regs cells
  obtain ⟨out,run,reg,mem⟩ := p.scheduled env grant k initial regs cells
  exact ⟨out,.combine run,⟨reg,mem⟩,grant.transport p.keeps_permissions,p.borrowed_accesses grant⟩

theorem Schedulable.inverse (p : Crypto.ARM64.Linked.LinkedExecution (PointAffine.ARM64.imageAt (base + destination .affine)) s ev t) :
    Schedulable base s ev t := by
  intro scope grant env k initial regs cells
  obtain ⟨out,run,reg,mem⟩ := p.scheduled env grant k initial regs cells
  exact ⟨out,.inverse run,⟨reg,mem⟩,grant.transport p.keeps_permissions,p.borrowed_accesses grant⟩

theorem Schedulable.field {j : Fin 8} (p : Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => leafImage base j) s ev t) :
    Schedulable base s ev t := by
  intro scope grant env k initial regs cells
  obtain ⟨out,run,reg,mem⟩ := p.scheduled env grant k initial regs cells
  exact ⟨out,.field run,⟨reg,mem⟩,grant.transport p.keeps_permissions,p.borrowed_accesses grant⟩

end Crypto.Secp256k1.Verify.ARM64
