import Proofs.BlsHashToG2.ARMChoice

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open EthLib.Cryptography.Bls (G2)
variable {q : G2}

theorem Exit.reported (x : Exit fast a s) (r : Report) : Exit fast a (report r s) :=
  ⟨x.valid,x.stack,x.saved,x.aligned,x.live,x.read,x.platform,x.vectors,x.scalar,x.fpsr,x.threadPointer⟩

def infinityRun (s : Arm64.State) := returned (report .infinity s)

theorem Cursor.infinity (h : Cursor l base fast a q 288 s)
    (p : Entry l msg dst base a) (fits : l.fits) (zero : q.isInfinity = true) :
    Outcome l fast a (infinityRun s) := by
  have ans := h.result.infinity p.inputs.room fits h.effect zero
  refine (h.exit.reported .infinity).outcome ?_
  unfold Output
  exact ans

theorem infinity_pair (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (fits : l.fits) (zero : q.isInfinity = true) (stack : a.sp = b.sp)
    (link : a.readReg64 .lr = b.readReg64 .lr) (x : Cursor l base fast a q (choice q) s)
    (y : Cursor l base fast b q (choice q) t) :
    ∃ e, List.length e = 9 ∧ LinkedExecution (imageAt base) s e (infinityRun s) ∧
      LinkedExecution (imageAt base) t e (infinityRun t) ∧
      Outcome l fast a (infinityRun s) ∧ Outcome l fast b (infinityRun t) := by
  rw [choice,if_pos zero] at x y
  have same : s.sp = t.sp := by
    rw [x.exit.stack,y.exit.stack,stack]
  have a₁ := x.infinity p fits zero
  have b₁ := y.infinity d fits zero

  have r := report_return (base := base) .infinity x.pc (p.image _ x.view) (x.exit.reported _)
  have u := report_return (base := base) .infinity y.pc (d.image _ y.view) (y.exit.reported _)
  rw [same,link] at r
  exact ⟨_,rfl,r,u,a₁,b₁⟩

#print axioms Exit.reported
#print axioms Cursor.infinity
#print axioms infinity_pair

end Crypto.BlsHashToG2.ARM64.Stages
