import Proofs.BlsSign.X86Request
import Proofs.BlsHashToG2Point.X86Serial
import Proofs.BlsSign.X86WorkerLink

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

open Crypto.BlsSkToPk (accepted)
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

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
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
def request (a : Cpu) := entered hasADX .point (afterGate a)

structure Setup (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (auth : Authority) (g : Grant l.child c top) (a : Cpu) : Prop where
  materials : Materials l (workerBase base) auth g msg dst a
  push : Push auth a
  canonical : canonical (workerBase base) = true
  resume : X86.canonical (base+89#64) = true
  direction : a.flags.df = false

theorem Setup.initial (p : Entry l msg dst base hasADX auth a) (h : Setup l msg dst base auth g a)
    (d : Decided l msg base a s) (ok : accepted (inputKey l a) = true)
    (fits : l.fits) {e : List Event}
    (df0 : s.flags.df = a.flags.df)
    (path : LinkedReplay (profileWrapperFamily hasADX base) auth s e (request s)) :
    Initial (workerBase base) auth g msg dst (request s) ∧
      BlsHashToG2Point.X86_64.Stages.ReturnSlot l.child (request s) := by
  have r := d.to_worker p ok fits h.canonical
  have w := (d.worker p ok fits r).1
  have df : (request s).flags.df = s.flags.df := congrArg (fun v => v.2.2.2.2.2) path.keeps_platform
  exact ⟨w.initial fits p h.materials r.pc r.live (df.trans (df0.trans h.direction)),
    w.link p.inputs.room fits r h.resume⟩

noncomputable def throughCost (g : Grant l.child c top) := 13 + (21 + g.plan.workerCost + suffixBound + 8)

inductive Through (base : Address) (auth : Authority) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) :
    Cpu → List Event → Cpu → Prop where
  | run {a u e f} (front : LinkedReplay (profileWrapperFamily hasADX base) auth a e (request a))
      (point : Serial (workerBase base) auth g msg dst (request a) f u) :
      Through base auth g msg dst a (e ++ f) u

theorem through_pair (p : Entry l msg dst base hasADX auth a) (q : Entry l msg dst base hasADX auth b)
    (d : Decided l msg base a s) (f : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (da : s.flags.df = a.flags.df) (db : t.flags.df = b.flags.df)
    (fits : l.fits) (stack : (a.regs.get .rsp) = (b.regs.get .rsp))
    (x : Setup l msg dst base auth g a) (y : Setup l msg dst base auth g b) :
    ∃ u v e, List.length e ≤ throughCost g ∧ Through base auth g msg dst s e u ∧
      Through base auth g msg dst t e v ∧
      BlsHashToG2Point.X86_64.Stages.Outcome l.child (request s) u ∧
      BlsHashToG2Point.X86_64.Stages.Outcome l.child (request t) v := by
  obtain ⟨e,len,left,right⟩ := d.request_pair p q f ok ok' fits stack x.push y.push

  obtain ⟨a₁,a₂⟩ := x.initial p d ok fits da left
  obtain ⟨b₁,b₂⟩ := y.initial q f ok' fits db right
  obtain ⟨u,v,events,n,i,j,r,res⟩ := serial_pair a₁ b₁ a₂ b₂
  exact ⟨u,v,e++events,by rw [List.length_append];exact Nat.add_le_add len n,
    .run left i,.run right j,r,res⟩

#print axioms Setup.initial
#print axioms through_pair

end Crypto.BlsSign.X86_64.Stages
