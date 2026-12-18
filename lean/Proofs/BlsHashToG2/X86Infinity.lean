import Proofs.BlsHashToG2.X86Choice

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

open EthLib.Cryptography.Bls (G2)
variable {q : G2}

theorem Exit.reported (x : Exit a s) (r : Report) : Exit a (report r s) := by
  refine ⟨x.valid,?_,x.saved,x.live,x.link,x.target⟩
  simp (config := {decide := true}) [report,Regs.get_set_ne,x.stack]

def infinityRun (s : Cpu) := execute finish (report .infinity s)

theorem Cursor.infinity (h : Cursor l base a q 286 s)
    (p : Entry l msg dst base fast ra a) (fits : l.fits) (zero : q.isInfinity = true) :
    Outcome l a (infinityRun s) := by
  have ans := h.result.infinity p.inputs.room fits h.effect zero
  refine (h.exit.reported .infinity).outcome ?_
  unfold Output
  unfold report
  rw [Regs.get_set_same]
  exact ans

theorem infinity_pair (p : Entry l msg dst base fast ra a) (d : Entry l msg dst base fast rb b)
    (fits : l.fits) (zero : q.isInfinity = true) (stack : (a.regs.get .rsp) = (b.regs.get .rsp))
    (x : Cursor l base a q (choice q) s)
    (y : Cursor l base b q (choice q) t) :
    ∃ e, List.length e = 9 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e (infinityRun s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t e (infinityRun t) ∧
      Outcome l a (infinityRun s) ∧ Outcome l b (infinityRun t) := by
  rw [choice,if_pos zero] at x y
  have same : (s.regs.get .rsp) = (t.regs.get .rsp) := by
    rw [x.exit.stack,y.exit.stack,stack]
  have a₁ := x.infinity p fits zero
  have b₁ := y.infinity d fits zero

  have e := x.exit.reported .infinity
  have f := y.exit.reported .infinity
  obtain ⟨v,n,r,u⟩ := report_return (base := base) .infinity x.pc y.pc same (p.image _ x.view)
    (d.image _ y.view) p.code d.code e f (p.grants e) (d.grants f)
  exact ⟨v,n,r,u,a₁,b₁⟩

#print axioms Exit.reported
#print axioms Cursor.infinity
#print axioms infinity_pair

end Crypto.BlsHashToG2.X86_64.Stages
