import Proofs.KzgVerifyCellKzgProofBatch.RISCVReport

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.RISCV64 (leave)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

def finish (small : Bool) (t : CPU) := execute (leave .cell) (mark small t)
def finishLog (small : Bool) (t : CPU) :=
  reportLog small t ++ observations (leave .cell) (mark small t)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {small : Bool}

structure ExitGrants (c : Context) (small : Bool) (t : CPU) : Prop where
  head : Allowed c (failure small) t
  tail : Allowed c .restore (mark small t)

theorem Waiting.path (h : Waiting c s small t) (image : Installed c t)
    (g : ExitGrants c small t) :
    Path c t (finishLog small t) (finish small t) := by
  have pos := (reported h.pc).1
  have head := step (failure small) h.pc image g.head
  have last := step .restore pos (keep head image) g.tail
  exact head.append last

theorem Waiting.trace (h : Waiting c s small t) (k : Waiting c u small w)
    (stk : s.reg 2 = u.reg 2) :
    finishLog small t = finishLog small w := by
  have eq : Entrance.stack s = Entrance.stack u := by simp only [Entrance.stack,stk]
  have sp := h.stack.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans k.stack.symm)
  obtain ⟨a,b,_⟩ := reported h.pc
  obtain ⟨d,g,_⟩ := reported k.pc
  have pc := a.trans d.symm
  have post := b.trans (sp.trans g.symm)
  rw [finishLog,finishLog,reportSame small (h.pc.trans k.pc.symm)]
  have logs := ExitTrace.return_events _ _ pc post
  rw [log,log] at logs
  rw [logs]

theorem finishCost (small : Bool) (t : CPU) : (finishLog small t).length = 17 := by
  cases small <;> rfl

#print axioms Waiting.path
#print axioms Waiting.trace
#print axioms finishCost
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks
