import Proofs.KzgVerifyCellKzgProofBatch.ARMArrayInitial

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem)

structure ArrayAccess (c : Context) (l : Layout) (v : Input) (s : State) : Prop extends Screen c l v s where
  arrays : ∀ t, Passed c l v s t → Arrays.Writable t

variable {c : Context} {l : Layout} {v : Input} {s t u : State}

theorem ScreenPath.append {xs ys} (path : ScreenPath c v s xs t) (tail : Path c t ys u) :
    ScreenPath c v s (xs ++ ys) u := by
  cases path with
  | early a => exact .early (a.append tail)
  | scan a b d => rw [List.append_assoc]; exact .scan a b (d.append tail)

theorem ArrayAccess.paired (h : ArrayAccess c l v s) (g : ArrayAccess c l v t)
    (sp : s.sp = t.sp)
    (ret : (frameMem s 96).read64 (s.sp - 96#64 + 8#64) =
      (frameMem t 96).read64 (t.sp - 96#64 + 8#64)) :
    ∃ u w log, ScreenPath c v s log u ∧ ScreenPath c v t log w ∧
      log.length ≤ 5 * v.indices.length + 85 ∧
      ((NoOutput s u v ∧ NoOutput t w v) ∨
        (Arrays.Initial c l v s u ∧ Arrays.Initial c l v t w)) := by
  obtain ⟨u,w,log,left,right,bound,route⟩ := h.toScreen.paired g.toScreen sp ret
  rcases route with done | ⟨p,q⟩
  · exact ⟨u,w,log,left,right,by omega,.inl done⟩
  have a : Arrays.Start c l v s u := ⟨p,h.arrays u p⟩
  have b : Arrays.Start c l v t w := ⟨q,g.arrays w q⟩
  have same : stack s = stack t := by simp only [stack,sp]
  have stk := p.kept.stack.trans ((congrArg Crypto.BlsMillerLoop.Stack.body same).trans q.kept.stack.symm)
  obtain ⟨events,m,n,len⟩ := a.paired b stk
  refine ⟨_,_,_,left.append m,right.append n,?_,.inr ⟨a.initial h.entry,b.initial g.entry⟩⟩
  rw [List.length_append,len]
  omega

#print axioms ArrayAccess.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
