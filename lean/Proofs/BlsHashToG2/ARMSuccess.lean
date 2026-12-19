import Proofs.BlsHashToG2.ARMWriting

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


def successRun (s : Arm64.State) := returned (report .ok s)

theorem Writing.success (h : Writing l base fast a 4 252 s) :
    Outcome l fast a (successRun s) := by
  have ans := h.packed.finish
  refine (h.exit.reported .ok).outcome ?_
  unfold Output
  exact ans

theorem success_pair (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (stack : a.sp = b.sp)
    (link : a.readReg64 .lr = b.readReg64 .lr) (x : Writing l base fast a 4 252 s)
    (y : Writing l base fast b 4 252 t) :
    ∃ e, List.length e = 9 ∧ LinkedExecution (imageAt base) s e (successRun s) ∧
      LinkedExecution (imageAt base) t e (successRun t) ∧
      Outcome l fast a (successRun s) ∧ Outcome l fast b (successRun t) := by
  have same : s.sp = t.sp := by
    rw [x.exit.stack,y.exit.stack,stack]
  have a₁ := x.success
  have b₁ := y.success

  have r := report_return (base := base) .ok x.pc (p.image _ x.view) (x.exit.reported _)
  have u := report_return (base := base) .ok y.pc (d.image _ y.view) (y.exit.reported _)
  rw [same,link] at r
  exact ⟨_,rfl,r,u,a₁,b₁⟩

#print axioms Writing.success
#print axioms success_pair

end Crypto.BlsHashToG2.ARM64.Stages
