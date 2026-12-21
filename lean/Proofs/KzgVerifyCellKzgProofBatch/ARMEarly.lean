import Proofs.KzgVerifyCellKzgProofBatch.ARMReport

set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 2400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.ARM64 (leave frameBase leave_effect)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)

def finish (small : Bool) (t : State) := runDecoded (leave .cell) (mark small t)
def finishLog (small : Bool) (t : State) :=
  reportLog small t ++ decodedEvents (leave .cell) (mark small t)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {small : Bool}

theorem Waiting.readable (h : Waiting c s small t) (e : Entry l v s) :
    ExitTrace.Readable (mark small t) ∧
    frameBase .cell (mark small t) = s.sp - 96#64 ∧ (mark small t).mem = frameMem s 96 := by
  obtain ⟨_,sp,mem,_⟩ := reported h.pc
  have fb : frameBase .cell (mark small t) = s.sp - 96#64 := by
    simp only [frameBase,sp,h.stack]
    change s.sp - 240#64 + 144#64 = _
    bv_omega
  have m := mem.trans h.mem
  refine ⟨⟨?_,?_⟩,fb,m⟩
  · rw [fb,e.frame.aligned]
    rfl
  · rw [fb,m]
    exact e.frame.read

theorem Waiting.path (h : Waiting c s small t) (image : Installed c t)
    (e : Entry l v s) :
    Path c t (finishLog small t) (finish small t) := by
  obtain ⟨pos,_,_,health⟩ := reported h.pc
  have ok := health.trans h.live
  obtain ⟨read,_,_⟩ := h.readable e
  have tail : Allowed c .restore (mark small t) :=
    (leave_effect .cell _ read.1 read.2).2.1.trans ok
  have head := step (failure small) h.pc image ok
  have last := step .restore pos (keep head image) tail
  exact head.append last

theorem Waiting.trace (h : Waiting c s small t) (k : Waiting c u small w)
    (stk : s.sp = u.sp)
    (e : Entry l v s) (f : Entry l v u)
    (ret : (frameMem s 96).read64 (s.sp - 96#64 + 8#64) =
      (frameMem u 96).read64 (u.sp - 96#64 + 8#64)) :
    finishLog small t = finishLog small w := by
  have eq : Entrance.stack s = Entrance.stack u := by simp only [Entrance.stack,stk]
  have sp := h.stack.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans k.stack.symm)
  obtain ⟨a,b,_,_⟩ := reported h.pc
  obtain ⟨d,g,_,_⟩ := reported k.pc
  have pc := a.trans d.symm
  have post := b.trans (sp.trans g.symm)
  rw [finishLog,finishLog,reportSame small (h.pc.trans k.pc.symm) sp]
  obtain ⟨read,base,mem⟩ := h.readable e
  obtain ⟨read',base',mem'⟩ := k.readable f
  rw [ExitTrace.return_events _ read,ExitTrace.return_events _ read',base,base',mem,mem',
    pc,post,ret,stk]

theorem finishCost (small : Bool) (t : State) : (finishLog small t).length = 10 := by
  cases small <;> rfl

#print axioms Waiting.path
#print axioms Waiting.trace
#print axioms finishCost
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
