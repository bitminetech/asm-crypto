import Proofs.KzgVerifyCellKzgProofBatch.X86Report

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.X86_64 (leave)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

def finish (small : Bool) (t : Cpu) := execute (leave .cell) (mark small t)
def finishLog (small : Bool) (t : Cpu) :=
  reportLog small t ++ rangeEvents (leave .cell) (mark small t)

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {small : Bool}

structure ExitGrants (c : Context) (small : Bool) (t : Cpu) : Prop where
  head : Allowed c (failure small) t
  tail : Allowed c .restore (mark small t)
  target : canonical (c.base + 2327#64) = true

theorem Waiting.path (h : Waiting c s small t) (image : Installed c t)
    (g : ExitGrants c small t) :
    Path c t (finishLog small t) (finish small t) := by
  have pos := (reported h.pc h.live g.target).1
  have head := step (failure small) h.pc image g.head
  have last := step .restore pos (keep head image) g.tail
  exact head.append last

theorem Waiting.trace (h : Waiting c s small t) (k : Waiting c u small w)
    (stk : s.regs.get .rsp = u.regs.get .rsp)
    (can : canonical (c.base + 2327#64) = true) :
    finishLog small t = finishLog small w := by
  have eq : Entrance.stack s = Entrance.stack u := by simp only [Entrance.stack,stk]
  have sp := h.stack.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans k.stack.symm)
  obtain ⟨a,b,_,live⟩ := reported h.pc h.live can
  obtain ⟨d,g,_,ok⟩ := reported k.pc k.live can
  have pc := a.trans d.symm
  have post := b.trans (sp.trans g.symm)
  rw [finishLog,finishLog,reportSame small (h.pc.trans k.pc.symm) h.live k.live]
  rw [ExitTrace.return_events _ live,ExitTrace.return_events _ ok,pc,post]

theorem finishCost (small : Bool) (t : Cpu) : (finishLog small t).length = 10 := by
  cases small <;> rfl

#print axioms Waiting.path
#print axioms Waiting.trace
#print axioms finishCost
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks
