import Proofs.KzgVerifyBlobKzgProof.Workspace
import Proofs.KzgEvaluate.Layout

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof

open Crypto.Baseline (Address)
open Crypto.BlsMillerLoop (Stack)

variable {l : Layout} {v : Input} {k : Stack} {f : BatchInverse.Stack}

theorem Workspace.eval_in (w : Workspace l v) (p : Address) (hp : l.eval.live p) :
    (l.scratch v).Contains p := by
  rcases hp with (z|poly)|(tmp|y)
  · rw [point] at z
    exact w.valid.area_in w.room p (w.worker.inside .z p z)
  · exact w.poly_in p poly
  · exact w.temp_in p tmp
  · rw [dest] at y
    exact w.valid.area_in w.room p (w.worker.inside .y p y)

theorem eval_layout (s : Space l v k) (w : Workspace l v)
    (sp : f.top = k.child) (fit : f.bytes ≤ k.depth) (save : 64 + f.saved ≤ f.caller)
    (align : f.low.toNat % 16 = 0) (offset : (f.caller - f.saved) % 8 = 0) :
    Evaluate.Layout l.eval f := by
  have room := fit.trans (Stack.available s.room)
  rw [← sp] at room
  refine ⟨w.eval,w.aligned,⟨room,save⟩,align,?_,offset⟩
  intro p hp stack
  rw [BatchInverse.Stack.area,sp] at stack
  exact s.scratch p ⟨Stack.child_in s.room fit p stack,w.eval_in p hp⟩

#print axioms Workspace.eval_in
#print axioms eval_layout

end Crypto.Kzg.VerifyBlobKzgProof
