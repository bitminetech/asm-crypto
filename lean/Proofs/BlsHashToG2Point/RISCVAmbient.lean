import Proofs.BlsHashToG2Point.RISCVWalk
import Proofs.BlsHashToG2Point.RISCVSegments
import Proofs.BlsHashToG2Point.RISCVGrants
import Proofs.BlsSimpleSwu.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Address BorrowScope CallAccess)
open Crypto.BlsClearCofactor.RISCV64 (Included Permits Trace Ambient)
open Crypto.BlsClearCofactor.RISCV64 (Live Retired Retirement)
open Crypto.BlsXmd.RISCV64 (Context)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrictPerm)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage linked_stable)

open Crypto.BlsClearCofactor.RISCV64 (Physical retire_ops retire_fp2)
variable {s t u a b entry : CPU} {sc small : BorrowScope} {base top : Addr}
  {e f : Trace} {tick : Nat} {m n : Machine} {ctx : Ambient sc}

inductive Scheduled {sc : BorrowScope} (ctx : Ambient sc) :
    Nat → Machine → CPU → CPU → Trace → Machine → CPU → CPU → Prop where
  | regular {i m s a e n t b} (source : Walk s e t)
      (path : BlsG2Uncompress.RISCV64.Scheduled ctx.schedule i m a e n b)
      (steps : Retirement ctx.schedule i m a e n b) : Scheduled ctx i m s a e n t b
  | iso {l k base i m s a e n t b} (h : IsoCall.Setup l k base sc s)
      (source : IsoCall.Run h e t)
      (path : BlsIsoMapG2.RISCV64.SailPath ctx.schedule
        (BlsIsoMapG2.RISCV64.inverseBase s) i m a e n b)
      (steps : Retirement ctx.schedule i m a e n b) : Scheduled ctx i m s a e n t b
  | clear {i m s a e n t b} (path : Physical s ctx i m s a e n t b)
      (steps : Retirement ctx.schedule i m a e n b) : Scheduled ctx i m s a e n t b
  | hash {i m s a e n t b} (c : Context) (source : BlsXmd.RISCV64.Path c s e t)
      (path : BlsXmd.RISCV64.Schedule ctx.schedule i m a e n b) : Scheduled ctx i m s a e n t b
  | append {i m s a e n t b f r u d} (head : Scheduled ctx i m s a e n t b)
      (tail : Scheduled ctx (i+e.length) n t b f r u d) :
      Scheduled ctx i m s a (e ++ f) r u d

structure Realized (ctx : Ambient sc) (s : CPU) (e : Trace) (t : CPU) : Prop where
  run : ∀ (tick : Nat) {m : Machine} {a : CPU}, Live sc m s a →
    ∃ n b, Scheduled ctx tick m s a e n t b ∧ Live sc n t b ∧ SystemRegistersAgree m n ∧ Permits sc e

theorem Realized.append (x : Realized ctx s e t) (y : Realized ctx t f u) :
    Realized ctx s (e ++ f) u := by
  constructor
  intro tick m a live
  obtain ⟨n,b,first,next,sys,held⟩ := x.run tick live
  obtain ⟨last,d,second,finish,fixed,other⟩ := y.run (tick+e.length) next
  exact ⟨last,d,.append first second,finish,sys.trans fixed,
    fun row hr => (List.mem_append.mp hr).elim (held row) (other row)⟩

theorem Realized.regular (path : Walk s e t) (p : Grants sc base s) : Realized ctx s e t := by
  constructor
  intro tick m a live
  obtain ⟨raw,n,b,eq,frame,way,state,sys,agree⟩ :=
    path.retire (env := ctx.schedule) ctx.ram tick p.identity.symm live.agree live.board live.state
  have outside (q : Addr) (away : ¬sc.exclusive q) : t.mem.cells q = s.mem.cells q :=
    path.stable.readonly_cell q (Bool.eq_false_iff.mpr fun w => away (p.permissions.write q w))
  have seen := (p.keep path.stable.permissions).identity.trans eq
  have same := recover seen outside frame
  subst raw
  exact ⟨n,b,.regular path way (BlsSimpleSwu.RISCV64.retirement way),
    ⟨live.board.of_system sys,state,agree⟩,sys,path.borrowed p.permissions⟩

theorem iso_retirement {env : MemorySchedule sc.protected}
    (path : BlsIsoMapG2.RISCV64.SailPath env base tick m s e n t) :
    Retirement env tick m s e n t := by
  induction path with
  | nil => exact .nil ..
  | segment run => exact retire_ops run
  | inverse run => exact retire_fp2 run
  | append _ _ x y => exact x.append y

#print axioms Realized.append
#print axioms Realized.regular
#print axioms iso_retirement

end Crypto.BlsHashToG2Point.RISCV64.Stages
