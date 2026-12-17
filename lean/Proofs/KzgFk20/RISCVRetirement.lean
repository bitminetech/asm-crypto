import Proofs.KzgFk20.RISCVRealize
import Proofs.KzgG1Lincomb.RISCVEqual
import Proofs.KzgG1Fft.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 6000000

open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Retirement retire_ops retire_power)
open Crypto.Baseline (BorrowScope Region)

namespace Crypto.Kzg.Fk20.RISCV64
variable {P Q : Addr → Prop} {env : MemorySchedule P} {other : MemorySchedule Q}
  {tick offset : Nat} {m n : Machine} {s t : CPU} {es : Events}

theorem offset_ops {α : Type} {proj : Nat × LeanRV64D.instruction → Option α}
    {width : α → Nat} {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (same : ∀ i u, env.advance i u = other.advance (offset + i) u)
    (run : OpSchedule proj width apply observe env tick m s es n t) :
    OpSchedule proj width apply observe other (offset + tick) m s es n t := by
  induction run with
  | nil => exact .nil ..
  | cons decoded projection step _ ih =>
    rw [same] at decoded step ih ⊢
    exact .cons decoded projection step ih

theorem offset_retirement (same : ∀ i u, env.advance i u = other.advance (offset + i) u)
    (run : Retirement env tick m s es n t) : Retirement other (offset + tick) m s es n t := by
  induction run with
  | nil => exact .nil ..
  | cons step localRun _ ih =>
    rw [same] at step
    refine .cons step ?_ ih
    rcases localRun with ⟨α,proj,width,apply,observe,h⟩ | h
    · exact .inl ⟨α,proj,width,apply,observe,offset_ops same h⟩
    · right;rw [same] at h;exact h

open Crypto.X25519.Invert.RISCV64 (Op)
theorem SailRun.retirement {pc : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick m s es n t} (path : SailRun pc env tick m s es n t) :
    Retirement env tick m s es n t := by
  induction path with
  | nil => exact .nil ..
  | @cons tick m next final s out op ast events r _ decoded proj step _ ih =>
    refine .cons step (.inl ⟨Op,project r,Op.width,Op.step,Op.accesses,?_⟩) ih
    exact .cons (op := op) decoded proj step (.nil ..)


theorem retire_affine {sc : BorrowScope} {sched : MemorySchedule sc.protected} {base : Addr}
    (run : Crypto.BlsG1Affine.RISCV64.SailPath sched base tick m s es n t) :
    Retirement sched tick m s es n t := by
  induction run with
  | nil => exact .nil ..
  | segment h => exact retire_ops h
  | multiply h => exact retire_ops h
  | inverse h =>
    obtain ⟨front,middle,back,_,_,_,before,entered,after,rfl,a,link,rfl,b,d⟩ := h.retires
    refine (retire_ops a).append ?_
    exact .cons link (.inr ⟨rfl,rfl,_,rfl⟩) ((retire_power b).append (retire_ops d))
  | append _ _ a b => exact a.append b

theorem retire_compression {base : Addr} {c : Crypto.BlsG1Compress.RISCV64.Caller base}
    {ctx : c.Environment} (run : Crypto.BlsG1Compress.RISCV64.ShiftedExecution ctx m s es t n) :
    Retirement ctx.schedule 0 m s es n t := by
  obtain ⟨parts,_,_,_,_,_,_,_,_,_,_,_,_,a,b,c₁,d,f,g,h,_,_,rfl⟩ := run
  have x := retire_ops a
  have y := x.append (by simpa only [Nat.zero_add] using retire_affine b)
  have z := y.append (by simpa only [List.length_append,Nat.zero_add] using retire_ops c₁)
  have w := z.append (by simpa only [List.length_append,Nat.zero_add] using retire_ops d)
  have k := w.append (by simpa only [List.length_append,Nat.zero_add] using retire_ops f)
  have l := k.append (by simpa only [List.length_append,Nat.zero_add] using retire_ops g)
  simpa only [Crypto.BlsG1Compress.RISCV64.Events.all,List.append_assoc] using
    (l.append (by simpa only [List.length_append,Nat.zero_add] using retire_ops h))

theorem Session.FinalPath.retirement {rom : Region → Prop} {w : Session} {a : Session.Ambient rom w}
    (path : Session.FinalPath a tick m s es n t) :
    Retirement a.schedule tick m s es n t := by
  induction path with
  | nil => exact .nil ..
  | main run => exact run.retirement
  | linear _ _ run => exact run.retirement
  | fft _ _ run => exact run.retirement
  | roots run => exact retire_ops run
  | compress ctx same run => exact offset_retirement same (retire_compression run)
  | append _ _ a b => exact a.append b

#print axioms Session.FinalPath.retirement
end Crypto.Kzg.Fk20.RISCV64
