import Proofs.KzgVerifyImpl.RISCVProductP
import Proofs.KzgVerifyImpl.RISCVProductQ
import Proofs.BlsPairingCheck.RISCVSchedule

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.RISCV64.Stages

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
open Crypto.BlsHashToG2Point.RISCV64.Stages (recover)
open Crypto.BlsClearCofactor.RISCV64 (retire_ops)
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

theorem Realized.pairing (p : BlsPairingCheck.RISCV64.Path s sc s x t) (place : Placement s sc) :
    Realized ctx s x t := by
  constructor
  intro tick m a now
  obtain ⟨n,b,path,state,sys,agree⟩ := p.sail place ctx.schedule tick now.agree now.board now.state
  exact ⟨n,b,.pairing path,⟨now.board.of_system sys,state,agree⟩,sys,p.rights⟩

theorem Realized.regular (path : Walk s e t) (p : Grants sc base s) : Realized ctx s (nativeEvents e) t := by
  constructor
  intro tick m a live
  obtain ⟨raw,n,b,eq,frame,way,state,sys,agree⟩ :=
    path.retire (env := ctx.schedule) ctx.ram tick p.identity.symm live.agree live.board live.state
  have outside (q : Addr) (away : ¬sc.exclusive q) : t.mem.cells q = s.mem.cells q :=
    path.stable.readonly_cell q (Bool.eq_false_iff.mpr fun w => away (p.permissions.write q w))
  have seen := (p.keep path.stable.permissions).identity.trans eq
  have same := recover seen outside frame
  subst raw
  exact ⟨n,b,.native (BlsSimpleSwu.RISCV64.retirement way),
    ⟨live.board.of_system sys,state,agree⟩,sys,nativeRights (path.borrowed p.permissions)⟩


theorem Realized.mulP (p : Grants sc base s)
    (code : Crypto.RISCV64.Linked.Loaded (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s) s.mem)
    (exec : ∀ i, s.mem.canExec ((Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s).address i)
      (Crypto.Keccak256.byteLength ((Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s).bytes i) + 2) = true)
    (path : Crypto.RISCV64.Linked.Replay (Crypto.BlsG1Mul.Standard.RISCV64.imagesAt s) s e t) : Realized ctx s (nativeEvents e) t := by
  constructor
  intro tick m a live
  have pr := ProductP.installed code exec p ctx
  have rights := path.borrowed_accesses p.permissions
  obtain ⟨n,b,_,native,next,sys⟩ := ProductP.walk ctx tick pr path rights live
  exact ⟨n,b,.native (retire_ops native),next,sys,nativeRights rights⟩

theorem Realized.mulQ (p : Grants sc base s)
    (code : Crypto.RISCV64.Linked.Loaded (Crypto.BlsG2Mul.Standard.RISCV64.linkedAt s) s.mem)
    (exec : ∀ i, s.mem.canExec ((Crypto.BlsG2Mul.Standard.RISCV64.linkedAt s).address i)
      (Crypto.Keccak256.byteLength ((Crypto.BlsG2Mul.Standard.RISCV64.linkedAt s).bytes i) + 2) = true)
    (path : Crypto.RISCV64.Linked.Replay (Crypto.BlsG2Mul.Standard.RISCV64.linkedAt s) s e t) : Realized ctx s (nativeEvents e) t := by
  constructor
  intro tick m a live
  have pr := ProductQ.installed code exec p ctx
  have rights := path.borrowed_accesses p.permissions
  obtain ⟨n,b,_,native,next,sys⟩ := ProductQ.walk ctx tick pr path rights live
  exact ⟨n,b,.native (retire_ops native),next,sys,nativeRights rights⟩

#print axioms Realized.append
#print axioms Realized.pairing
#print axioms Realized.regular
#print axioms Realized.mulP
#print axioms Realized.mulQ

end Crypto.Kzg.VerifyImpl.RISCV64.Stages
