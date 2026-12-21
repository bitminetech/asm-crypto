import Proofs.KzgRecoverCellsAndKzgProofs.X86IndexExit

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks

open X86
open Crypto.X86_64 (Event)

structure Screen (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop extends Start c l v s where
  launch : Dispatch c l v s → Launch c l v s
  scan : Launch c l v s → ScanAccess c l v s
  restore : Launch c l v s → ¬ (BatchImages.IndexCheck.Request.recover v).Continue → Allowed c .restore (tested s v)

/-- Split at the call and return so each replay uses the image containing its instructions. -/
inductive ScreenPath (c : Context) (v : Input) (s : Cpu) : List Event → Cpu → Prop where
  | early {xs t} (exit : Path c s xs t) : ScreenPath c v s xs t
  | scan {xs ys zs t} (entry : Path c s xs (invoked s v))
      (check : ScanReplay c v s ys)
      (resume : Path c (inspected s v) zs t) : ScreenPath c v s (xs ++ ys ++ zs) t

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu}

attribute [local irreducible] beforeCall inspected tested returned

theorem Screen.paired (h : Screen c l v s) (g : Screen c l v t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u w log, ScreenPath c v s log u ∧ ScreenPath c v t log w ∧
      log.length ≤ 5 * v.indices.length + 53 ∧
      ((NoOutput s u v ∧ NoOutput t w v) ∨ (Passed c l v s u ∧ Passed c l v t w)) := by
  obtain ⟨u,w,log,left,right,bound,route⟩ := h.toStart.paired g.toStart sp
  rcases route with ⟨a,b⟩ | ⟨ds,es,_,_⟩
  · exact ⟨u,w,log,.early left,.early right,by omega,.inl ⟨a,b⟩⟩
  have d := h.launch ds
  have e := g.launch es
  obtain ⟨xs,ys,zs,p,q,j,k,len⟩ := d.scanPaired e (h.scan d) (g.scan e) sp
  by_cases ok : (BatchImages.IndexCheck.Request.recover v).Continue
  · exact ⟨_,_,_,.scan p j.replay j.branch,.scan q k.replay k.branch,by omega,
      .inr ⟨(j.next d).1 ok,(k.next e).1 ok⟩⟩
  have a := (j.next d).2 ok
  have b := (k.next e).2 ok
  have endLeft := a.path (h.restore d ok)
  have endRight := b.path (g.restore e ok)
  rw [← a.trace b sp] at endRight
  refine ⟨_,_,_,.scan p j.replay (j.branch.append endLeft),
    .scan q k.replay (k.branch.append endRight),?_,
    .inl ⟨a.done h.entry,b.done g.entry⟩⟩
  rw [← List.append_assoc,List.length_append,returnCost]
  omega

#print axioms Screen.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
