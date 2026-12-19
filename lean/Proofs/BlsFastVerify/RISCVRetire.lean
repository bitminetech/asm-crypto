import Proofs.BlsFastVerify.RISCVSumPair
import Proofs.KzgFk20.RISCVShifted
import Proofs.BlsG2Uncompress.RISCVRootStable

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

open Wrapper
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] start dispatch

open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live Trace)
open Crypto.BlsG2Decode.RISCV64 (nested)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside key_retained key_resumed
  Allowed Log Scheduled Realized)
open Crypto.BlsKeyValidatePoint.RISCV64 (native_agree_reg)

variable {sc : BorrowScope} {ctx other : Ambient sc} {tick : Nat} {m n m' n' : Machine}
  {x y z x' y' : CPU} {e : Trace} {log : Log}

open Crypto.BlsG2Uncompress.RISCV64 (Stable linked_stable poly_stable power_stable linked_inverse_stable)

theorem affine_stable (r : BlsG1Affine.RISCV64.Ambient.FullPath u s e t) : Stable s t := by
  induction r with
  | nil => exact .refl _
  | segment run => exact linked_stable run
  | multiply _ run => exact poly_stable run
  | inverse _ a d g =>
    exact ((linked_inverse_stable (poly_stable a)).trans (power_stable d)).trans (poly_stable g)
  | append _ _ a b => exact a.trans b

theorem compression_stable (r : BlsG1Compress.RISCV64.FullPath base u s e t) : Stable s t := by
  induction r with
  | wrapper path => exact linked_stable path
  | affine _ path => exact affine_stable path
  | field _ path => exact poly_stable path
  | append _ _ a b => exact a.trans b

open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort (OpSchedule)
open Crypto.BlsClearCofactor.RISCV64 (Retirement retire_ops retire_power)
variable {P Q : Addr → Prop} {env : MemorySchedule P} {outer : MemorySchedule Q}
  {offset : Nat} {es : Trace}

theorem offset_ops {α : Type} {proj : Nat × LeanRV64D.instruction → Option α}
    {width : α → Nat} {apply : α → CPU → CPU} {observe : α → CPU → List Access}
    (same : ∀ i u, env.advance i u = outer.advance (offset + i) u)
    (run : OpSchedule proj width apply observe env tick m s es n t) :
    OpSchedule proj width apply observe outer (offset + tick) m s es n t := by
  induction run with
  | nil => exact .nil ..
  | cons decoded projection step _ ih =>
    rw [same] at decoded step ih ⊢
    exact .cons decoded projection step ih

theorem offset_retirement (same : ∀ i u, env.advance i u = outer.advance (offset + i) u)
    (run : Retirement env tick m s es n t) : Retirement outer (offset + tick) m s es n t := by
  induction run with
  | nil => exact .nil ..
  | cons step localRun _ ih =>
    rw [same] at step
    refine .cons step ?_ ih
    rcases localRun with ⟨α,proj,width,apply,observe,h⟩ | h
    · exact .inl ⟨α,proj,width,apply,observe,offset_ops same h⟩
    · right;rw [same] at h;exact h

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

#print axioms affine_stable
#print axioms compression_stable
#print axioms offset_ops
#print axioms offset_retirement
#print axioms retire_affine
#print axioms retire_compression

end Crypto.BlsFastVerify.RISCV64.Stages
