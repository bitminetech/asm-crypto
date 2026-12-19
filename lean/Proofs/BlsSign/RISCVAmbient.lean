import Proofs.BlsSign.RISCVMulSchedule
import Proofs.BlsSign.RISCVWalk

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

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
  {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}

inductive Scheduled {sc : BorrowScope} (ctx : Ambient sc) :
    Nat → Machine → CPU → CPU → Trace → Machine → CPU → CPU → Prop where
  | core {i m s a e n t b} (source : BlsHashToG2Point.RISCV64.Stages.Scheduled ctx i m s a e n t b) :
      Scheduled ctx i m s a e n t b
  | multiply {base i m a e n t b} (d : BlsG2Mul.Standard.RISCV64.Resources base)
      (run : MulRun d e t)
      (path : Crypto.RISCV64.Linked.Scheduled (BlsG2Mul.Standard.RISCV64.linkedAt d.cpu) ctx.schedule i a e b)
      (native : BlsG2Mul.Standard.RISCV64.SailRun ctx.schedule i m a e n b)
      (steps : Retirement ctx.schedule i m a e n b) : Scheduled ctx i m d.cpu a e n t b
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


theorem Realized.mul {d : BlsG2Mul.Standard.RISCV64.Resources base} (h : MulRun d e t)
    (p : Grants sc top d.cpu) : Realized ctx d.cpu e t := by
  constructor
  intro tick m a live
  have pr := Multiplier.installed d p ctx
  have rights := h.path.borrowed_accesses p.permissions
  obtain ⟨n,b,path,native,next,sys⟩ := Multiplier.walk ctx tick pr h.path rights live
  exact ⟨n,b,.multiply d h path native (retire_ops native),next,sys,rights⟩

theorem MulHop.realize (h : MulHop base s e t) (code : TextImage riscvInstructions base s)
    (p : Grants sc (workerBase base) s) : Realized ctx s e t := by
  cases h with
  | run d front run =>
    have w := wrapper_walk front code
    exact (Realized.walk w p).append (.mul run (p.keep w.stable.permissions))

theorem Through.realize (h : Through base sc g msg dst t e s) (p : Initial l msg dst base sc g a)
    (fits : l.fits) (code : TextImage riscvInstructions base t) (k : Grants sc (workerBase base) t)
    (inc : Included c.sc sc) : Realized ctx t e s := by
  cases h with
  | run front point =>
    have w := wrapper_walk front code
    exact (Realized.walk w k).append
      (.core (point.realize (k.keep w.stable.permissions) inc (p.setup fits).ram))

theorem Serial.realize (h : Serial base sc g msg dst a e s) (p : Initial l msg dst base sc g a)
    (k : Grants sc (workerBase base) a) (inc : Included c.sc sc)
    (secret : ParserText base a)
    (exec : a.mem.canExec base (Crypto.Keccak256.byteLength riscvInstructions + 2) = true) :
    Realized ctx a e s := by
  have code (t : CPU) (v : View l a t) : TextImage riscvInstructions base t := by
    refine ⟨(p.entry.image t v).bytes,?_⟩
    rw [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (congrFun v.access.perms)]
    exact exec
  have origin := code a (.refl a)
  cases h with
  | early start d path =>
    have w := start.walk origin secret
    exact .walk (w.append (wrapper_walk path (code _ d.frame.view))) k
  | stop start d _ fits hash v path =>
    have w := start.walk origin secret
    have point := hash.realize (ctx := ctx) p fits (code _ d.frame.view) (k.keep w.stable.permissions) inc
    exact ((Realized.walk w k).append point).append
      (.walk (wrapper_walk path (code _ v)) (k.keep v.access.perms))
  | success start d _ fits hash v branch ready mul product enc encoded release =>
    have w := start.walk origin secret
    have point := hash.realize (ctx := ctx) p fits (code _ d.frame.view) (k.keep w.stable.permissions) inc
    have first := (Realized.walk w k).append point
    have second := first.append (.walk (wrapper_walk branch (code _ v)) (k.keep v.access.perms))
    have third := second.append (mul.realize (code _ ready) (k.keep ready.access.perms))
    have fourth := third.append (.walk (enc.walk (code _ product)) (k.keep product.access.perms))
    exact fourth.append (.walk (wrapper_walk release (code _ encoded)) (k.keep encoded.access.perms))

#print axioms Realized.append
#print axioms Realized.core
#print axioms Realized.walk
#print axioms Realized.mul
#print axioms MulHop.realize
#print axioms Through.realize
#print axioms Serial.realize

end Crypto.BlsSign.RISCV64.Stages
