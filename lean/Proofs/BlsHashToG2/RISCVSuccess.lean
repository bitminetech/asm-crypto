import Proofs.BlsHashToG2.RISCVWriting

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


def successRun (s : CPU) := returned (report .ok s)

theorem Writing.success (h : Writing l base a 4 154 s)
    (p : Entry l msg dst base a) :
    Outcome l a (successRun s) := by
  have ans := h.packed.finish
  refine (h.exit.reported .ok).outcome ?_ p.aligned
  unfold Output
  unfold report
  rw [Crypto.RISCV64.reg_put]
  exact ans

theorem success_pair (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (stack : (a.reg 2) = (b.reg 2))
    (x : Writing l base a 4 154 s)
    (y : Writing l base b 4 154 t) :
    ∃ e, List.length e = 16 ∧ Replay base s e (successRun s) ∧
      Replay base t e (successRun t) ∧
      Outcome l a (successRun s) ∧ Outcome l b (successRun t) := by
  have same : (s.reg 2) = (t.reg 2) := by
    change s.reg 2#5 = t.reg 2#5; change a.reg 2#5 = b.reg 2#5 at stack
    rw [x.exit.stack,y.exit.stack,stack]
  have a₁ := x.success p
  have b₁ := y.success d

  obtain ⟨v,n,r,u⟩ := report_return (base := base) .ok x.pc y.pc same (p.image _ x.view)
    (d.image _ y.view) (p.code _ x.view) (d.code _ y.view)
    (p.restore_read x.exit x.view) (d.restore_read y.exit y.view)
  exact ⟨v,n,r,u,a₁,b₁⟩

#print axioms Writing.success
#print axioms success_pair

end Crypto.BlsHashToG2.RISCV64.Stages
