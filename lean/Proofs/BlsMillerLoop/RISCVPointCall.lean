import Proofs.BlsMillerLoop.RISCVPointData

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def pointSite (add : Bool) := if add then Site.addition else Site.double

def pointCost (add : Bool) := 5 + if add then addLimit else doubleLimit

theorem point_call {other : CPU} (a : Active start b k s) (d : Active other b k t) (same : start.pc = other.pc)
    (g : Calls start b k s) (j : Calls other b k t)
    (h : PointData start b k m s) (l : PointData other b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (ra : OnRow b left.length s) (rd : OnRow b left.length t)
    (pos : s.pc = start.pc + BitVec.ofNat 64 (pointSite add).beginAt)
    (pos' : t.pc = other.pc + BitVec.ofNat 64 (pointSite add).beginAt)
    (src : s.reg 10 = b.row left.length + 288#64) (dst : t.reg 10 = b.row left.length + 288#64)
    (hs : Walk b (memory s) add left (r::right) f) (ht : Walk b (memory t) add left (r::right) f) :
    ∃ u w, ∃ es : Trace, es.length ≤ pointCost add ∧
      Path start s es u ∧ Path other t es w ∧
      (Active start b k u ∧ Carried s u ∧ Impact b k (memory s) (memory u) ∧
        u.pc = (pointSite add).linkValue start.pc ∧ Pending b (memory u) add left right r f) ∧
      (Active other b k w ∧ Carried t w ∧ Impact b k (memory t) (memory w) ∧
        w.pc = (pointSite add).linkValue other.pc ∧ Pending b (memory w) add left right r f) := by
  have hi := hs.position
  cases add
  · obtain ⟨p,args⟩ := prepare_double pa ra.position src
    obtain ⟨q,otherArgs⟩ := prepare_double pd rd.position dst
    have x := a.launch g Site.double pos p
    have y := d.launch j Site.double pos' q
    obtain ⟨_,rightPath⟩ := x.communication y a d pos pos' same
    have ctx := h.after x.path (x.dispatch.impact a.fits).outside
    have ctx' := l.after y.path (y.dispatch.impact d.fits).outside
    have entryL : (Site.double.child start.pc s).pc = stepBase false start.pc := rfl
    have entryR : (Site.double.child other.pc t).pc = stepBase false other.pc := rfl
    have ready := ctx.ready x.ready g.stackAligned entryL
    have ready' := ctx'.ready y.ready j.stackAligned entryR
    have ab : DoubleArgs b left.length (Site.double.child start.pc s) :=
      DoubleArgs.called start.pc Site.double.offset Site.double.delta args
    have cd : DoubleArgs b left.length (Site.double.child other.pc t) :=
      DoubleArgs.called other.pc Site.double.offset Site.double.delta otherArgs
    have room : 1200 ≤ k.depth := by have := h.room;omega
    have e := ab.entry hi (ctx.table false) ctx.same ready room
    have e' := cd.entry hi (ctx'.table false) ctx'.same ready' room
    obtain ⟨u,w,events,limit,r1,r2,⟨ret,imp,result⟩,ret',imp',result'⟩ :=
      ab.paired cd (x.dispatch.walk a.fits a.access.frame hs)
        (y.dispatch.walk d.fits d.access.frame ht) a.access.frame a.fits room
        x.ready.top y.ready.top entryL entryR same e e' x.ready.link y.ready.link
    obtain ⟨act,regs,frame,pc⟩ := x.rejoin a ret r1 imp
    obtain ⟨act',regs',frame',pc'⟩ := y.rejoin d ret' r2 imp'
    refine ⟨u,w,_,?_,x.path.append r1,rightPath.append r2,
      ⟨act,regs,frame,pc,result⟩,act',regs',frame',pc',result'⟩
    rw [List.length_append]
    exact Nat.add_le_add (Site.double.limit s) limit
  · obtain ⟨p,args⟩ := prepare_add pa ra.position src
    obtain ⟨q,otherArgs⟩ := prepare_add pd rd.position dst
    have x := a.launch g Site.addition pos p
    have y := d.launch j Site.addition pos' q
    obtain ⟨_,rightPath⟩ := x.communication y a d pos pos' same
    have ctx := h.after x.path (x.dispatch.impact a.fits).outside
    have ctx' := l.after y.path (y.dispatch.impact d.fits).outside
    have entryL : (Site.addition.child start.pc s).pc = stepBase true start.pc := rfl
    have entryR : (Site.addition.child other.pc t).pc = stepBase true other.pc := rfl
    have ready := ctx.ready x.ready g.stackAligned entryL
    have ready' := ctx'.ready y.ready j.stackAligned entryR
    have ab : AddArgs b left.length (Site.addition.child start.pc s) :=
      AddArgs.called start.pc Site.addition.offset Site.addition.delta args
    have cd : AddArgs b left.length (Site.addition.child other.pc t) :=
      AddArgs.called other.pc Site.addition.offset Site.addition.delta otherArgs
    have room : 2784 ≤ k.depth := h.room
    have e := ab.entry hi (ctx.table true) ctx.same ready room
    have e' := cd.entry hi (ctx'.table true) ctx'.same ready' room
    obtain ⟨u,w,events,limit,r1,r2,⟨ret,imp,result⟩,ret',imp',result'⟩ :=
      ab.paired cd (x.dispatch.walk a.fits a.access.frame hs)
        (y.dispatch.walk d.fits d.access.frame ht) a.access.frame a.fits room
        x.ready.top y.ready.top entryL entryR same e e' x.ready.link y.ready.link (ctx.sumSuffix entryL) (ctx'.sumSuffix entryR)
    obtain ⟨act,regs,frame,pc⟩ := x.rejoin a ret r1 imp
    obtain ⟨act',regs',frame',pc'⟩ := y.rejoin d ret' r2 imp'
    refine ⟨u,w,_,?_,x.path.append r1,rightPath.append r2,
      ⟨act,regs,frame,pc,result⟩,act',regs',frame',pc',result'⟩
    rw [List.length_append]
    exact Nat.add_le_add (Site.addition.limit s) limit

#print axioms point_call

end Crypto.BlsMillerLoop.RISCV64
