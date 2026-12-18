import Proofs.BlsHashToG2Point.RISCVAmbient
import Proofs.BlsHashToG2Point.RISCVSerial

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
variable {l : Layout} {c : Context} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst}

theorem Route.realize {addr : Addr} (h : Route l addr sc s e t) (p : Grants sc base s) :
    Realized ctx s e t := by
  cases h with
  | convert h r => exact .regular (convert_walk h r) p
  | add h r => exact .regular (sum_walk h r) p
  | map h r => exact .regular r.path p
  | iso h r =>
    constructor
    intro tick m a live
    obtain ⟨n,b,way,state,sys,agree⟩ :=
      r.path.scheduled ctx.schedule ctx.ram tick live.board live.state live.agree
    exact ⟨n,b,.iso h r way (iso_retirement way),⟨live.board.of_system sys,state,agree⟩,
      sys,r.path.borrowed⟩

theorem Path.realize (path : Path l base top sc s e t) (p : Grants sc base s)
    (space : CofactorSpace l base top sc) :
    Realized ctx s e t ∧ Grants sc base t := by
  induction path with
  | wrapper ready run =>
    have walk := wrapper_walk run ready p.executable
    exact ⟨.regular walk p,p.keep walk.stable.permissions⟩
  | append _ _ left right =>
    obtain ⟨x,q⟩ := left p
    obtain ⟨y,r⟩ := right q
    exact ⟨x.append y,r⟩
  | @child a i start log last active entry run =>
    refine ⟨?_,p.keep run.retained.perms⟩
    cases run with
    | early r => exact r.realize p
    | clear eq h env r =>
      subst i
      have inc := space.bounds start entry.pc entry.stack entry.operands
      obtain ⟨_,_,trace⟩ := r.complete.history
      constructor
      intro tick m a live
      obtain ⟨n,b,actual⟩ := replay_segments trace.segments inc ctx tick live
      exact ⟨n,b,.clear actual.path actual.path.retirement,actual.live,actual.stable,actual.permitted⟩

theorem Realized.worker (h : Expanded g s t e) (inc : Included c.sc sc) :
    Realized ctx s e t := by
  constructor
  intro tick m a live
  obtain ⟨n,b,run,state,sys,agree,rights⟩ := schedule_worker inc ctx.ram h.path ctx.schedule tick a
    live.agree live.board live.state
  exact ⟨n,b,.hash c h.path run,⟨live.board.of_system sys,state,agree⟩,sys,rights⟩

theorem Serial.realize (h : Serial base sc g msg dst a e s) (p : Grants sc base a)
    (inc : Included c.sc sc) (space : CofactorSpace l base top sc) :
    Realized ctx a e s := by
  cases h with
  | finish body ret =>
    cases body with
    | run pre _ expanded suf _ =>
      obtain ⟨x,q⟩ := pre.realize (ctx := ctx) p space
      have middle := Realized.worker (ctx := ctx) expanded inc
      have next := q.keep (funext expanded.path.retained.perm)
      obtain ⟨y,r⟩ := suf.realize (ctx := ctx) next space
      exact ((x.append middle).append y).append (ret.realize r space).1

#print axioms Route.realize
#print axioms Path.realize
#print axioms Realized.worker
#print axioms Serial.realize

end Crypto.BlsHashToG2Point.RISCV64.Stages
