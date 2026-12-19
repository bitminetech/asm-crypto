import Proofs.BlsMillerLoop.X86PointData

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def pointSite (add : Bool) := if add then Site.addition else Site.double

def pointCost (add : Bool) := 5 + if add then addLimit else doubleLimit

theorem point_call {other : Cpu} {auth' : Authority} (a : Active start auth b k s) (d : Active other auth' b k t) (same : start.rip = other.rip)
    (g : Calls start auth b k s) (j : Calls other auth' b k t)
    (h : PointData start auth b k m s) (l : PointData other auth' b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (ra : OnRow b left.length s) (rd : OnRow b left.length t)
    (pos : s.rip = start.rip + BitVec.ofNat 64 (pointSite add).beginAt)
    (pos' : t.rip = other.rip + BitVec.ofNat 64 (pointSite add).beginAt)
    (hs : Walk b (memory s) add left (r::right) f) (ht : Walk b (memory t) add left (r::right) f) :
    ∃ u w, ∃ es : List Event, es.length ≤ pointCost add ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      (Active start auth b k u ∧ Carried s u ∧ Impact b k (memory s) (memory u) ∧
        u.rip = (pointSite add).linkValue start.rip ∧ Pending b (memory u) add left right r f) ∧
      (Active other auth' b k w ∧ Carried t w ∧ Impact b k (memory t) (memory w) ∧
        w.rip = (pointSite add).linkValue other.rip ∧ Pending b (memory w) add left right r f) := by
  have hi := hs.position
  cases add
  · obtain ⟨p,args⟩ := prepare_double pa ra.position a.live
    obtain ⟨q,otherArgs⟩ := prepare_double pd rd.position d.live
    have x := a.launch g Site.double pos p
    have y := d.launch j Site.double pos' q
    obtain ⟨link,rightPath⟩ := x.communication y a d pos pos' same
    have ctx := h.after x.path (x.dispatch.impact a.fits).outside
    have ctx' := l.after y.path (y.dispatch.impact d.fits).outside
    have entryL : (Site.double.child start.rip s).rip = stepBase false start.rip := rfl
    have entryR : (Site.double.child other.rip t).rip = stepBase false other.rip := rfl
    have ready := ctx.ready x.ready g.stackAligned entryL
    have ready' := ctx'.ready y.ready j.stackAligned entryR
    have ab : DoubleArgs b left.length (Site.double.child start.rip s) :=
      DoubleArgs.called start.rip Site.double.offset Site.double.delta args
    have cd : DoubleArgs b left.length (Site.double.child other.rip t) :=
      DoubleArgs.called other.rip Site.double.offset Site.double.delta otherArgs
    have room : 1144 ≤ k.depth := by have := h.room;omega
    have e := ab.entry hi (ctx.table false) ctx.same ready room
    have e' := cd.entry hi (ctx'.table false) ctx'.same ready' room
    obtain ⟨u,w,events,limit,r1,r2,⟨ret,imp,result⟩,ret',imp',result'⟩ :=
      ab.paired cd (x.dispatch.walk a.fits a.access.frame hs)
        (y.dispatch.walk d.fits d.access.frame ht) a.access.frame a.fits room
        x.ready.top y.ready.top entryL entryR same link e e'
    obtain ⟨act,regs,frame,pc⟩ := x.rejoin a ret r1 imp
    obtain ⟨act',regs',frame',pc'⟩ := y.rejoin d ret' r2 imp'
    refine ⟨u,w,_,?_,x.path.append r1,rightPath.append r2,
      ⟨act,regs,frame,pc,result⟩,act',regs',frame',pc',result'⟩
    rw [List.length_append]
    exact Nat.add_le_add (Site.double.limit start.rip s) limit
  · obtain ⟨p,args⟩ := prepare_add pa ra.position a.live
    obtain ⟨q,otherArgs⟩ := prepare_add pd rd.position d.live
    have x := a.launch g Site.addition pos p
    have y := d.launch j Site.addition pos' q
    obtain ⟨link,rightPath⟩ := x.communication y a d pos pos' same
    have ctx := h.after x.path (x.dispatch.impact a.fits).outside
    have ctx' := l.after y.path (y.dispatch.impact d.fits).outside
    have entryL : (Site.addition.child start.rip s).rip = stepBase true start.rip := rfl
    have entryR : (Site.addition.child other.rip t).rip = stepBase true other.rip := rfl
    have ready := ctx.ready x.ready g.stackAligned entryL
    have ready' := ctx'.ready y.ready j.stackAligned entryR
    have ab : AddArgs b left.length (Site.addition.child start.rip s) :=
      AddArgs.called start.rip Site.addition.offset Site.addition.delta args
    have cd : AddArgs b left.length (Site.addition.child other.rip t) :=
      AddArgs.called other.rip Site.addition.offset Site.addition.delta otherArgs
    have room : 2712 ≤ k.depth := h.room
    have e := ab.entry hi (ctx.table true) ctx.same ready room
    have e' := cd.entry hi (ctx'.table true) ctx'.same ready' room
    obtain ⟨u,w,events,limit,r1,r2,⟨ret,imp,result⟩,ret',imp',result'⟩ :=
      ab.paired cd (x.dispatch.walk a.fits a.access.frame hs)
        (y.dispatch.walk d.fits d.access.frame ht) a.access.frame a.fits room
        x.ready.top y.ready.top entryL entryR same link e e'
    obtain ⟨act,regs,frame,pc⟩ := x.rejoin a ret r1 imp
    obtain ⟨act',regs',frame',pc'⟩ := y.rejoin d ret' r2 imp'
    refine ⟨u,w,_,?_,x.path.append r1,rightPath.append r2,
      ⟨act,regs,frame,pc,result⟩,act',regs',frame',pc',result'⟩
    rw [List.length_append]
    exact Nat.add_le_add (Site.addition.limit start.rip s) limit

#print axioms point_call

end Crypto.BlsMillerLoop.X86_64
