import Proofs.BlsHashToG2.RISCVChoice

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


open EthLib.Cryptography.Bls (G2)
variable {q : G2}

theorem Exit.reported (x : Exit a s) (r : Report) : Exit a (report r s) := by
  refine ⟨x.valid,?_,x.saved,?_,?_⟩
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance] using x.stack
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance] using x.gp
  · simpa (config := {decide := true}) [report,Crypto.RISCV64.reg_put,
      Crypto.RISCV64.reg_advance] using x.tp

def infinityRun (s : CPU) := returned (report .infinity s)

theorem Cursor.infinity (h : Cursor l base a q 186 s)
    (p : Entry l msg dst base a) (fits : l.fits) (zero : q.isInfinity = true) :
    Outcome l a (infinityRun s) := by
  have ans := h.result.infinity p.inputs.room fits h.effect zero
  refine (h.exit.reported .infinity).outcome ?_ p.aligned
  unfold Output
  unfold report
  rw [Crypto.RISCV64.reg_put]
  exact ans

theorem infinity_pair (p : Entry l msg dst base a) (d : Entry l msg dst base b)
    (fits : l.fits) (zero : q.isInfinity = true) (stack : (a.reg 2) = (b.reg 2))
    (x : Cursor l base a q (choice q) s)
    (y : Cursor l base b q (choice q) t) :
    ∃ e, List.length e = 16 ∧ Replay base s e (infinityRun s) ∧
      Replay base t e (infinityRun t) ∧
      Outcome l a (infinityRun s) ∧ Outcome l b (infinityRun t) := by
  rw [choice,if_pos zero] at x y
  have same : (s.reg 2) = (t.reg 2) := by
    change s.reg 2#5 = t.reg 2#5; change a.reg 2#5 = b.reg 2#5 at stack
    rw [x.exit.stack,y.exit.stack,stack]
  have a₁ := x.infinity p fits zero
  have b₁ := y.infinity d fits zero

  obtain ⟨v,n,r,u⟩ := report_return (base := base) .infinity x.pc y.pc same (p.image _ x.view)
    (d.image _ y.view) (p.code _ x.view) (d.code _ y.view)
    (p.restore_read x.exit x.view) (d.restore_read y.exit y.view)
  exact ⟨v,n,r,u,a₁,b₁⟩

#print axioms Exit.reported
#print axioms Cursor.infinity
#print axioms infinity_pair

end Crypto.BlsHashToG2.RISCV64.Stages
