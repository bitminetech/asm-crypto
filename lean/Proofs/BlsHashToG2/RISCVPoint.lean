import Proofs.BlsHashToG2.RISCVLaunch
import Proofs.BlsHashToG2Point.RISCVSerial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsXmd.RISCV64 (Context)
open BlsHashToG2Point.RISCV64 (Grant)
open BlsHashToG2Point.RISCV64.Stages (Serial Initial suffixBound serial_pair)

variable {top : Address} {c : Context} {g : Grant l.child c top}
variable {sc : BorrowScope}

def workerBase (base : Address) := base + BitVec.ofInt 64 CallSite.point.delta
def request (base : Address) (a : CPU) := entered .point base (gateEnd a)

structure Setup (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child l.dst)
    (base : Address) (sc : BorrowScope) (g : Grant l.child c top) (a : CPU) : Prop where
  materials : Materials l (workerBase base) sc g msg dst a
  ram : BlsHashToG2Point.RISCV64.Stages.CofactorSpace l.child (workerBase base) top sc
  resume : (base+76#64) &&& ~~~(1#64) = base+76#64

theorem Setup.initial (p : Entry l msg dst base a) (h : Setup l msg dst base sc g a) (fits : l.fits) :
    Initial (workerBase base) sc g msg dst (request base a) ∧
      (request base a).reg 1 &&& ~~~(1#64) = (request base a).reg 1 := by
  have r := entered_effect .point base (gateEnd a)
  have w := p.inputs.worker (Stages.saved a) fits r
  refine ⟨w.initial fits p h.materials r.pc,?_⟩
  change (request base a).reg 1#5 &&& ~~~(1#64) = (request base a).reg 1#5
  unfold request
  rw [r.link]
  exact h.resume

noncomputable def throughCost (g : Grant l.child c top) := 31 + (31 + g.plan.workerCost + suffixBound + 15)

inductive Through (base : Address) (sc : BorrowScope) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child l.dst) :
    CPU → List (List Access) → CPU → Prop where
  | run {a u e f} (front : Replay base a e (request base a))
      (point : Serial (workerBase base) sc g msg dst (request base a) f u) :
      Through base sc g msg dst a (e ++ f) u

theorem through_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (fits : l.fits) (stack : (a.reg 2) = (b.reg 2))
    (x : Setup l msg dst base sc g a) (y : Setup l msg dst base sc g b) :
    ∃ u v e, List.length e ≤ throughCost g ∧ Through base sc g msg dst a e u ∧
      Through base sc g msg dst b e v ∧
      BlsHashToG2Point.RISCV64.Stages.Outcome l.child (request base a) u ∧
      BlsHashToG2Point.RISCV64.Stages.Outcome l.child (request base b) v := by
  obtain ⟨e,len,left,right⟩ := p.launch q fits stack

  obtain ⟨a₁,a₂⟩ := x.initial p fits
  obtain ⟨b₁,b₂⟩ := y.initial q fits
  obtain ⟨u,v,f,n,i,j,r,s⟩ := serial_pair a₁ b₁ x.ram a₂ b₂
  exact ⟨u,v,e++f,by rw [List.length_append];exact Nat.add_le_add len n,
    .run left i,.run right j,r,s⟩

#print axioms Setup.initial
#print axioms through_pair

end Crypto.BlsHashToG2.RISCV64.Stages
