import Proofs.BlsSign.RISCVRequest
import Proofs.BlsHashToG2Point.RISCVSerial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.BlsSkToPk (accepted)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsXmd.RISCV64 (Context)
open BlsHashToG2Point.RISCV64 (Grant)
open BlsHashToG2Point.RISCV64.Stages (Serial Initial suffixBound serial_pair)

variable {top : Address} {c : Context} {g : Grant l.child c top}
variable {sc : BorrowScope}

def workerBase (base : Address) := base + BitVec.ofInt 64 CallSite.point.delta
def request (base : Address) (a : CPU) := entered .point base (afterGate a)

structure Setup (l : Layout) (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST)
    (base : Address) (sc : BorrowScope) (g : Grant l.child c top) (a : CPU) : Prop where
  materials : Materials l (workerBase base) sc g msg dst a
  ram : BlsHashToG2Point.RISCV64.Stages.CofactorSpace l.child (workerBase base) top sc
  resume : (base+86#64) &&& ~~~(1#64) = base+86#64

theorem Setup.initial (p : Entry l msg dst base a) (h : Setup l msg dst base sc g a) (d : Decided l msg base a s) (ok : accepted (inputKey l a) = true)
    (fits : l.fits) :
    Initial (workerBase base) sc g msg dst (request base s) ∧
      (request base s).reg 1 &&& ~~~(1#64) = (request base s).reg 1 := by
  have r := entered_effect .point base (afterGate s)
  have w := (d.worker p ok fits r).1
  refine ⟨w.initial fits p h.materials r.pc,?_⟩
  change (request base s).reg 1#5 &&& ~~~(1#64) = (request base s).reg 1#5
  unfold request
  rw [r.link]
  exact h.resume

noncomputable def throughCost (g : Grant l.child c top) := 13 + (31 + g.plan.workerCost + suffixBound + 15)

inductive Through (base : Address) (sc : BorrowScope) (g : Grant l.child c top)
    (msg : Input l.child l.msg) (dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST) :
    CPU → List (List Access) → CPU → Prop where
  | run {a u e f} (front : Replay base a e (request base a))
      (point : Serial (workerBase base) sc g msg dst (request base a) f u) :
      Through base sc g msg dst a (e ++ f) u

theorem through_pair (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (d : Decided l msg base a s) (f : Decided l msg base b t)
    (ok : accepted (inputKey l a) = true) (ok' : accepted (inputKey l b) = true)
    (fits : l.fits) (stack : (a.reg 2) = (b.reg 2))
    (x : Setup l msg dst base sc g a) (y : Setup l msg dst base sc g b) :
    ∃ u v e, List.length e ≤ throughCost g ∧ Through base sc g msg dst s e u ∧
      Through base sc g msg dst t e v ∧
      BlsHashToG2Point.RISCV64.Stages.Outcome l.child (request base s) u ∧
      BlsHashToG2Point.RISCV64.Stages.Outcome l.child (request base t) v := by
  obtain ⟨e,len,left,right⟩ := d.request_pair p q f ok ok' fits stack

  obtain ⟨a₁,a₂⟩ := x.initial p d ok fits
  obtain ⟨b₁,b₂⟩ := y.initial q f ok' fits
  obtain ⟨u,v,events,n,i,j,r,res⟩ := serial_pair a₁ b₁ x.ram a₂ b₂
  exact ⟨u,v,e++events,by rw [List.length_append];exact Nat.add_le_add len n,
    .run left i,.run right j,r,res⟩

#print axioms Setup.initial
#print axioms through_pair

end Crypto.BlsSign.RISCV64.Stages
