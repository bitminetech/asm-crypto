import Proofs.BlsHashToG2.RISCVWalk

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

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


open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsHashToG2Point.RISCV64 (Grant)
open Crypto.BlsHashToG2Point.RISCV64.Stages (Grants)
variable {l : Layout} {c : Context} {g : Grant l.child c top}
  {msg : Input l.child l.msg} {dst : Input l.child l.dst}

inductive Scheduled {sc : BorrowScope} (ctx : Ambient sc) :
    Nat → Machine → CPU → CPU → Trace → Machine → CPU → CPU → Prop where
  | core {i m s a e n t b} (source : BlsHashToG2Point.RISCV64.Stages.Scheduled ctx i m s a e n t b) :
      Scheduled ctx i m s a e n t b
  | affine {base l top i m s a e n t b}
      (h : BlsG2Affine.RISCV64.HashCaller.Ready l top base sc s)
      (r : BlsG2Affine.RISCV64.HashCaller.Run h e t)
      (path : BlsG2Affine.RISCV64.SailPath ctx.schedule
        (BlsG2Affine.RISCV64.inverseBase s) i m a e n b)
      (steps : Retirement ctx.schedule i m a e n b) : Scheduled ctx i m s a e n t b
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


theorem Realized.core (p : BlsHashToG2Point.RISCV64.Stages.Realized ctx s e t) :
    Realized ctx s e t := by
  constructor
  intro tick m a live
  obtain ⟨n,b,r,z,sys,access⟩ := p.run tick live
  exact ⟨n,b,.core r,z,sys,access⟩

theorem Realized.walk (path : Walk s e t) (p : Grants sc (workerBase base) s) :
    Realized ctx s e t :=
  .core (.regular path p)

theorem affine_retirement {env : MemorySchedule sc.protected}
    (path : BlsG2Affine.RISCV64.SailPath env base tick m s e n t) :
    Retirement env tick m s e n t := by
  induction path with
  | nil => exact .nil ..
  | segment run => exact retire_ops run
  | inverse run => exact retire_fp2 run
  | append _ _ x y => exact x.append y


theorem Realized.affine {h : BlsG2Affine.RISCV64.HashCaller.Ready l top base sc s}
    (r : BlsG2Affine.RISCV64.HashCaller.Run h e t) : Realized ctx s e t := by
  constructor
  intro tick m a live
  obtain ⟨n,b,way,state,sys,agree⟩ :=
    r.path.scheduled ctx.schedule ctx.ram tick live.board live.state live.agree
  exact ⟨n,b,.affine h r way (affine_retirement way),⟨live.board.of_system sys,state,agree⟩,
    sys,r.path.borrowed⟩

theorem AffineHop.realize (h : AffineHop l base sc s e t)
    (code : TextImage riscvInstructions base s) (p : Grants sc (workerBase base) s) :
    Realized ctx s e t ∧ TextImage riscvInstructions base t ∧ Grants sc (workerBase base) t := by
  cases h with
  | run front r =>
    have w := wrapper_walk front code
    have stable := w.stable.trans (BlsG2Affine.RISCV64.HashCaller.affine_stable r.path)
    exact ⟨(Realized.walk w p).append (.affine r),code.advance stable,p.keep stable.permissions⟩

theorem Through.realize (h : Through base sc g msg dst a e s) (p : Initial l msg dst base sc g a)
    (fits : l.fits) (code : TextImage riscvInstructions base a) (k : Grants sc (workerBase base) a)
    (inc : Included c.sc sc) : Realized ctx a e s := by
  cases h with
  | run front point =>
    have w := wrapper_walk front code
    exact (Realized.walk w k).append
      (.core (point.realize (k.keep w.stable.permissions) inc (p.setup fits).ram))

theorem Serial.realize (h : Serial base sc g msg dst a e s) (p : Initial l msg dst base sc g a)
    (k : Grants sc (workerBase base) a) (inc : Included c.sc sc)
    (exec : a.mem.canExec base (Crypto.Keccak256.byteLength riscvInstructions + 2) = true) :
    Realized ctx a e s := by
  have code (t : CPU) (v : View l a t) : TextImage riscvInstructions base t := by
    refine ⟨(p.entry.image t v).bytes,?_⟩
    rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun v.access.perms)]
    exact exec
  have origin := code a (.refl a)
  cases h with
  | short path => exact .walk (wrapper_walk path origin) k
  | stop fits hash v path =>
    exact (hash.realize p fits origin k inc).append
      (.walk (wrapper_walk path (code _ v)) (k.keep v.access.perms))
  | success fits hash v scan affine publish =>
    have w := wrapper_walk scan (code _ v)
    have mid := k.keep v.access.perms
    obtain ⟨r,text,after⟩ := affine.realize (ctx := ctx) ((code _ v).advance w.stable)
      (mid.keep w.stable.permissions)
    exact (((hash.realize p fits origin k inc).append (.walk w mid)).append r).append
      (.walk (publish.walk text) after)

#print axioms Realized.append
#print axioms Realized.core
#print axioms Realized.walk
#print axioms affine_retirement
#print axioms Realized.affine
#print axioms AffineHop.realize
#print axioms Through.realize
#print axioms Serial.realize

end Crypto.BlsHashToG2.RISCV64.Stages
