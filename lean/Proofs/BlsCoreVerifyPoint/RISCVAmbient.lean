import Proofs.BlsCoreVerifyPoint.RISCVWalk
import Proofs.BlsCoreVerifyPoint.RISCVPortable
import Proofs.BlsG2Decode.RISCVCalls
import Proofs.BlsPairingCheck.RISCVSchedule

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

open Crypto.BlsFp12Frobenius.RISCV64 (Observation nativeEvents nativeRights)
open Crypto.BlsClearCofactor.RISCV64 (Live extend)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Grants recover)
open Crypto.BlsG2Decode.RISCV64 (Tracked track_parser track_subgroup)
open Crypto.BlsG2Uncompress.RISCV64 (scope)
open Crypto.BlsG2InSubgroup.RISCV64 (scopeAt)
open Crypto.BlsPairingCheck.RISCV64 (Placement SailPath)

abbrev Log := List (List Observation)
variable {x y : Log}

def Allowed (sc : BorrowScope) (log : Log) :=
  ∀ row ∈ log, ∀ op ∈ row, CallAccess sc op.event

/-- One continuous schedule. The pairing path also records halfword reads. -/
inductive Scheduled {sc : BorrowScope} (ctx : Ambient sc) :
    Nat → Machine → CPU → Log → Machine → CPU → Prop where
  | native {i m a e n b} (path : BlsClearCofactor.RISCV64.Retirement ctx.schedule i m a e n b) :
      Scheduled ctx i m a (nativeEvents e) n b
  | hash {i m s a e n t b} (path : BlsHashToG2Point.RISCV64.Stages.Scheduled ctx i m s a e n t b) :
      Scheduled ctx i m a (nativeEvents e) n b
  | pairing {i m a e n b} (path : SailPath ctx.schedule i m a e n b) :
      Scheduled ctx i m a e n b
  | append {i m a e n b f last d} (left : Scheduled ctx i m a e n b)
      (right : Scheduled ctx (i+e.length) n b f last d) :
      Scheduled ctx i m a (e ++ f) last d

structure Realized (ctx : Ambient sc) (s : CPU) (x : Log) (t : CPU) : Prop where
  run : ∀ (tick : Nat) {m : Machine} {a : CPU}, Live sc m s a →
    ∃ n b, Scheduled ctx tick m a x n b ∧ Live sc n t b ∧ SystemRegistersAgree m n ∧ Allowed sc x

theorem Realized.append (p : Realized ctx s x t) (q : Realized ctx t y u) :
    Realized ctx s (x ++ y) u := by
  constructor
  intro tick m a now
  obtain ⟨n,b,first,next,sys,held⟩ := p.run tick now
  obtain ⟨last,d,second,finish,fixed,other⟩ := q.run (tick+x.length) next
  exact ⟨last,d,.append first second,finish,sys.trans fixed,
    fun row hr => (List.mem_append.mp hr).elim (held row) (other row)⟩

theorem Realized.hash (p : BlsHashToG2Point.RISCV64.Stages.Realized ctx s e t) :
    Realized ctx s (nativeEvents e) t := by
  constructor
  intro tick m a now
  obtain ⟨n,b,path,live,sys,rights⟩ := p.run tick now
  exact ⟨n,b,.hash path,live,sys,nativeRights rights⟩

theorem Realized.parse (p : ParseRun base s e t) (inc : Included (scope base s) sc) :
    Realized ctx s (nativeEvents e) t := by
  constructor
  intro tick m a now
  have rights : Permits (scope base s) e :=
    p.run.borrowed (BlsFp6Mul.RISCV64.restricted_scope _ _)
  obtain ⟨raw,n,b,seen,frame,run,state,sys,agree⟩ :=
    p.run.retire (env := ctx.restrict inc) (fun q h => ctx.ram q (inc.protectedAt q h))
      tick rfl (inc.restrict now.agree) now.board now.state
  have eq := recover seen p.frame frame
  subst raw
  have path : Tracked ctx.schedule tick m a e n b := (track_parser run).adapt rfl
  exact ⟨n,b,.native path.retirement,⟨now.board.of_system sys,state,
    extend now.agree agree p.frame (path.local_frame rights)⟩,sys,nativeRights (inc.permissions rights)⟩

theorem Realized.group (p : GroupRun base s e t) (inc : Included (scopeAt s) sc) :
    Realized ctx s (nativeEvents e) t := by
  constructor
  intro tick m a now
  obtain ⟨_,_,_,_,_,_,history⟩ := p.run
  obtain ⟨n,b,run⟩ := rescheduleGroup history.portable inc ctx tick
    (m := m) (a := a) ⟨now.board,now.state,now.agree⟩
  exact ⟨n,b,.native (track_subgroup run.path).retirement,⟨run.live.board,run.live.state,run.live.agree⟩,
    run.stable,nativeRights run.permitted⟩

theorem Realized.pairing (p : BlsPairingCheck.RISCV64.Path s sc s x t) (place : Placement s sc) :
    Realized ctx s x t := by
  constructor
  intro tick m a now
  obtain ⟨n,b,path,state,sys,agree⟩ := p.sail place ctx.schedule tick now.agree now.board now.state
  exact ⟨n,b,.pairing path,⟨now.board.of_system sys,state,agree⟩,sys,p.rights⟩

#print axioms Realized.append
#print axioms Realized.hash
#print axioms Realized.parse
#print axioms Realized.group
#print axioms Realized.pairing

end Crypto.BlsCoreVerifyPoint.RISCV64.Stages
