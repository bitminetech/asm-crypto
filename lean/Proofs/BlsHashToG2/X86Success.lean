import Proofs.BlsHashToG2.X86Writing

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

def successRun (s : Cpu) := execute finish (report .ok s)

theorem Writing.success (h : Writing l base a 4 263 s) :
    Outcome l a (successRun s) := by
  have ans := h.packed.finish
  refine (h.exit.reported .ok).outcome ?_
  unfold Output
  unfold report
  rw [Regs.get_set_same]
  exact ans

theorem success_pair (p : Entry l msg dst base fast ra a) (d : Entry l msg dst base fast rb b)
    (stack : (a.regs.get .rsp) = (b.regs.get .rsp))
    (x : Writing l base a 4 263 s)
    (y : Writing l base b 4 263 t) :
    ∃ e, List.length e = 9 ∧ LinkedReplay (profileWrapperFamily fast base) ra s e (successRun s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t e (successRun t) ∧
      Outcome l a (successRun s) ∧ Outcome l b (successRun t) := by
  have same : (s.regs.get .rsp) = (t.regs.get .rsp) := by
    rw [x.exit.stack,y.exit.stack,stack]
  have a₁ := x.success
  have b₁ := y.success

  have e := x.exit.reported .ok
  have f := y.exit.reported .ok
  obtain ⟨v,n,r,u⟩ := report_return (base := base) .ok x.pc y.pc same (p.image _ x.view)
    (d.image _ y.view) p.code d.code e f (p.grants e) (d.grants f)
  exact ⟨v,n,r,u,a₁,b₁⟩

#print axioms Writing.success
#print axioms success_pair

end Crypto.BlsHashToG2.X86_64.Stages
