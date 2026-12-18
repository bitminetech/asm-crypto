import Proofs.BlsHashToG2Point.RISCVRecover
import Proofs.BlsClearCofactor.RISCVPhysical

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)

open Crypto.BlsClearCofactor.RISCV64 (Live Retired Segments psi_retire psi2_retire arithmetic_retire)
variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

theorem replay_segments (plan : Segments entry small s e t) (inc : Included small sc)
    (ctx : Ambient sc) (tick : Nat) (now : Live sc m s a) :
    ∃ final out, Retired entry ctx tick m s a e final t out := by
  induction plan generalizing tick m a with
  | arithmetic pr run rights =>
    exact arithmetic_retire ctx tick
      ⟨pr.code,pr.place,fun p h => inc.protectedAt p (pr.held p h)⟩ run
      (inc.permissions rights) now
  | psi c sub run _ frame rights =>
    have nested : Included (BlsPsi.RISCV64.scope _ c.cpu) sc :=
      ⟨fun p h => inc.protectedAt p (sub.protectedAt p h),
       fun p h => inc.exclusiveAt p (sub.exclusiveAt p h)⟩
    obtain ⟨n,b,u,step,eq,outside⟩ := psi_retire entry ctx tick (c := c) nested run rights now
    have same := recover eq frame outside
    subst u
    exact ⟨n,b,step⟩
  | psi2 c sub run _ frame rights =>
    have nested : Included (BlsPsi2.RISCV64.scope _ c.cpu) sc :=
      ⟨fun p h => inc.protectedAt p (sub.protectedAt p h),
       fun p h => inc.exclusiveAt p (sub.exclusiveAt p h)⟩
    obtain ⟨n,b,u,step,eq,outside⟩ := psi2_retire entry ctx tick (c := c) nested run rights now
    have same := recover eq frame outside
    subst u
    exact ⟨n,b,step⟩
  | @append s t u e f _ _ left right =>
    obtain ⟨n,b,head⟩ := left tick now
    obtain ⟨last,v,tail⟩ := right (tick+e.length) head.live
    exact ⟨last,v,head.append tail⟩

#print axioms replay_segments

end Crypto.BlsHashToG2Point.RISCV64.Stages
