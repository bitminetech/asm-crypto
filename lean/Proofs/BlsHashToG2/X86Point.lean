import Proofs.BlsHashToG2.X86Launch
import Proofs.BlsHashToG2Point.X86Serial
import Proofs.BlsHashToG2.X86WorkerLink

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open Crypto.BlsXmd.X86_64 (Context)
open BlsHashToG2Point.X86_64 (Grant)
open BlsHashToG2Point.X86_64.Stages (Serial Initial suffixBound serial_pair)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile] {auth : Authority}

variable {top : Address} {c : Context} {g : Grant l.child c top}

def workerBase (base : Address) := CallSite.point.target hasADX base
def request (a : Cpu) := entered hasADX .point (gateEnd a)

structure Setup (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (base : Address) (auth : Authority) (g : Grant l.child c top) (a : Cpu) : Prop where
  materials : Materials l (workerBase base) auth g msg dst a
  push : Push auth a
  canonical : canonical (workerBase base) = true
  resume : X86.canonical (base+79#64) = true
  direction : a.flags.df = false

theorem Setup.initial (p : Entry l msg dst base hasADX auth a) (h : Setup l msg dst base auth g a)
    (fits : l.fits) {e : List Event}
    (path : LinkedReplay (profileWrapperFamily hasADX base) auth a e (request a)) :
    Initial (workerBase base) auth g msg dst (request a) ∧
      BlsHashToG2Point.X86_64.Stages.ReturnSlot l.child (request a) := by
  have r := p.to_worker fits h.canonical
  have w := p.inputs.worker p.capture fits r
  have df : (request a).flags.df = a.flags.df := congrArg (fun v => v.2.2.2.2.2) path.keeps_platform
  exact ⟨w.initial fits p h.materials r.pc r.live (df.trans h.direction),
    w.link p.inputs.room fits r h.resume⟩

noncomputable def throughCost (g : Grant l.child c top) := 22 + (21 + g.plan.workerCost + suffixBound + 8)

inductive Through (base : Address) (auth : Authority) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child l.dst) :
    Cpu → List Event → Cpu → Prop where
  | run {a u e f} (front : LinkedReplay (profileWrapperFamily hasADX base) auth a e (request a))
      (point : Serial (workerBase base) auth g msg dst (request a) f u) :
      Through base auth g msg dst a (e ++ f) u

theorem through_pair (p : Entry l msg dst base hasADX auth a) (q : Entry l msg dst base hasADX auth b)
    (fits : l.fits) (stack : (a.regs.get .rsp) = (b.regs.get .rsp))
    (x : Setup l msg dst base auth g a) (y : Setup l msg dst base auth g b) :
    ∃ u v e, List.length e ≤ throughCost g ∧ Through base auth g msg dst a e u ∧
      Through base auth g msg dst b e v ∧
      BlsHashToG2Point.X86_64.Stages.Outcome l.child (request a) u ∧
      BlsHashToG2Point.X86_64.Stages.Outcome l.child (request b) v := by
  obtain ⟨e,len,left,right⟩ := p.launch q fits stack x.push y.push

  obtain ⟨a₁,a₂⟩ := x.initial p fits left
  obtain ⟨b₁,b₂⟩ := y.initial q fits right
  obtain ⟨u,v,f,n,i,j,r,s⟩ := serial_pair a₁ b₁ a₂ b₂
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len n,
    .run left i,.run right j,r,s⟩

#print axioms Setup.initial
#print axioms through_pair

end Crypto.BlsHashToG2.X86_64.Stages
