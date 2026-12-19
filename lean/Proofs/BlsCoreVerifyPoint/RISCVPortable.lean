import Proofs.BlsCoreVerifyPoint.RISCVGroupNative
import Proofs.BlsHashToG2Point.RISCVRecover

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerifyPoint.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)

variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

open Crypto.BlsG2InSubgroup.RISCV64 (Live Retired Portable psi_retire psi2_retire arithmetic_retire)

theorem composeScopes {inner : BorrowScope} (i : Included inner small) (j : Included small sc) :
    Included inner sc :=
  ⟨fun p h => j.protectedAt p (i.protectedAt p h),fun p h => j.exclusiveAt p (i.exclusiveAt p h)⟩

open Crypto.BlsHashToG2Point.RISCV64.Stages (recover)

theorem rescheduleGroup (p : Portable entry small s e t) (i : Included small sc)
    (ctx : Ambient sc) (k : Nat) (now : Live sc m s a) :
    ∃ n b, Retired entry ctx k m s a e n t b := by
  induction p generalizing k m a with
  | arithmetic pr run rights =>
    exact arithmetic_retire ctx k ⟨pr.code,pr.place,fun q h => i.protectedAt q (pr.held q h)⟩
      run (i.permissions rights) now
  | psi sub run rights seen frame =>
    obtain ⟨n,b,u,path,viewed,kept⟩ := psi_retire entry ctx k (composeScopes sub i) run rights now
    have eq := recover (viewed.symm.trans seen) kept frame
    exact ⟨n,b,eq ▸ path⟩
  | psi2 sub run rights seen frame =>
    obtain ⟨n,b,u,path,viewed,kept⟩ := psi2_retire entry ctx k (composeScopes sub i) run rights now
    have eq := recover (viewed.symm.trans seen) kept frame
    exact ⟨n,b,eq ▸ path⟩
  | @append s e t f u _ _ ih jh =>
    obtain ⟨n,b,left⟩ := ih k now
    obtain ⟨last,d,right⟩ := jh (k+e.length) left.live
    exact ⟨last,d,left.append right⟩

#print axioms composeScopes
#print axioms rescheduleGroup

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
