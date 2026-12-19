import Proofs.BlsMillerLoop.ARMPointData

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

def pointSite (add : Bool) := if add then Site.addition else Site.double

def pointCost (add : Bool) := 5 + if add then addLimit else doubleLimit

theorem point_call (a : Active base b k s) (d : Active base b k t)
    (g : Calls base b k s) (j : Calls base b k t)
    (h : PointData base b k m s) (l : PointData base b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (ra : OnRow b left.length s) (rd : OnRow b left.length t)
    (pos : s.pc = base + BitVec.ofNat 64 (pointSite add).beginAt)
    (pos' : t.pc = base + BitVec.ofNat 64 (pointSite add).beginAt)
    (hs : Walk b (memory s) add left (r::right) f) (ht : Walk b (memory t) add left (r::right) f) :
    ∃ u w, ∃ es : List InstructionObservation, es.length ≤ pointCost add ∧
      Path base s es u ∧ Path base t es w ∧
      (Active base b k u ∧ Carried s u ∧ Impact b k (memory s) (memory u) ∧
        u.pc = (pointSite add).linkValue base ∧ Pending b (memory u) add left right r f) ∧
      (Active base b k w ∧ Carried t w ∧ Impact b k (memory t) (memory w) ∧
        w.pc = (pointSite add).linkValue base ∧ Pending b (memory w) add left right r f) := by
  have hi := hs.position
  cases add
  · obtain ⟨p,args⟩ := prepare_double pa ra.position
    obtain ⟨q,otherArgs⟩ := prepare_double pd rd.position
    have x := a.launch g Site.double pos p
    have y := d.launch j Site.double pos' q
    obtain ⟨link,rightPath⟩ := x.communication y a d pos pos'
    have ctx := h.after x.path (x.dispatch.impact a.fits).outside
    have ctx' := l.after y.path (y.dispatch.impact d.fits).outside
    have entryL : (Site.double.child base s).pc = stepBase false base := rfl
    have entryR : (Site.double.child base t).pc = stepBase false base := rfl
    have ready := ctx.ready x.ready g.stackAligned entryL
    have ready' := ctx'.ready y.ready j.stackAligned entryR
    have ab : DoubleArgs b left.length (Site.double.child base s) :=
      DoubleArgs.called base Site.double.offset Site.double.delta args
    have cd : DoubleArgs b left.length (Site.double.child base t) :=
      DoubleArgs.called base Site.double.offset Site.double.delta otherArgs
    have room : 1248 ≤ k.depth := by have := h.room;omega
    have e := ab.entry hi (ctx.table false) ctx.same ready room
    have e' := cd.entry hi (ctx'.table false) ctx'.same ready' room
    obtain ⟨u,w,events,limit,r1,r2,⟨ret,imp,result⟩,ret',imp',result'⟩ :=
      ab.paired cd (x.dispatch.walk a.fits a.access.frame hs)
        (y.dispatch.walk d.fits d.access.frame ht) a.access.frame a.fits room
        x.ready.top y.ready.top link e e'
    obtain ⟨act,regs,frame,pc⟩ := x.rejoin a ret r1 imp
    obtain ⟨act',regs',frame',pc'⟩ := y.rejoin d ret' r2 imp'
    refine ⟨u,w,_,?_,x.path.append r1,rightPath.append r2,
      ⟨act,regs,frame,pc,result⟩,act',regs',frame',pc',result'⟩
    rw [List.length_append]
    exact Nat.add_le_add (Site.double.limit s) limit
  · obtain ⟨p,args⟩ := prepare_add pa ra.position
    obtain ⟨q,otherArgs⟩ := prepare_add pd rd.position
    have x := a.launch g Site.addition pos p
    have y := d.launch j Site.addition pos' q
    obtain ⟨link,rightPath⟩ := x.communication y a d pos pos'
    have ctx := h.after x.path (x.dispatch.impact a.fits).outside
    have ctx' := l.after y.path (y.dispatch.impact d.fits).outside
    have entryL : (Site.addition.child base s).pc = stepBase true base := rfl
    have entryR : (Site.addition.child base t).pc = stepBase true base := rfl
    have ready := ctx.ready x.ready g.stackAligned entryL
    have ready' := ctx'.ready y.ready j.stackAligned entryR
    have ab : AddArgs b left.length (Site.addition.child base s) :=
      AddArgs.called base Site.addition.offset Site.addition.delta args
    have cd : AddArgs b left.length (Site.addition.child base t) :=
      AddArgs.called base Site.addition.offset Site.addition.delta otherArgs
    have room : 2816 ≤ k.depth := h.room
    have e := ab.entry hi (ctx.table true) ctx.same ready room
    have e' := cd.entry hi (ctx'.table true) ctx'.same ready' room
    obtain ⟨u,w,events,limit,r1,r2,⟨ret,imp,result⟩,ret',imp',result'⟩ :=
      ab.paired cd (x.dispatch.walk a.fits a.access.frame hs)
        (y.dispatch.walk d.fits d.access.frame ht) a.access.frame a.fits room
        x.ready.top y.ready.top link e e'
    obtain ⟨act,regs,frame,pc⟩ := x.rejoin a ret r1 imp
    obtain ⟨act',regs',frame',pc'⟩ := y.rejoin d ret' r2 imp'
    refine ⟨u,w,_,?_,x.path.append r1,rightPath.append r2,
      ⟨act,regs,frame,pc,result⟩,act',regs',frame',pc',result'⟩
    rw [List.length_append]
    exact Nat.add_le_add (Site.addition.limit s) limit

#print axioms point_call

end Crypto.BlsMillerLoop.ARM64
