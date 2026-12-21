import Proofs.KzgRecoverCellsAndKzgProofs.ARMIndexExit

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem)

structure Screen (c : Context) (l : Layout) (v : Input) (s : State) : Prop extends Start c l v s where
  launch : Dispatch c l v s → Launch c l v s
  scan : Launch c l v s → ScanAccess c l v s

/-- Split at the call and return so each replay uses the image containing its instructions. -/
inductive ScreenPath (c : Context) (v : Input) (s : State) : List InstructionObservation → State → Prop where
  | early {xs t} (exit : Path c s xs t) : ScreenPath c v s xs t
  | scan {xs ys zs t} (entry : Path c s xs (invoked s v))
      (check : ScanReplay c v s ys)
      (resume : Path c (inspected s v) zs t) : ScreenPath c v s (xs ++ ys ++ zs) t

variable {c : Context} {l : Layout} {v : Input} {s t : State}

attribute [local irreducible] beforeCall inspected tested returned

theorem Screen.paired (h : Screen c l v s) (g : Screen c l v t)
    (sp : s.sp = t.sp)
    (link : s.readReg64 .lr = t.readReg64 .lr) (ls : s.status = .Running) (lt : t.status = .Running) :
    ∃ u w log, ScreenPath c v s log u ∧ ScreenPath c v t log w ∧
      log.length ≤ 5 * v.indices.length + 55 ∧
      ((NoOutput s u v ∧ NoOutput t w v) ∨ (Passed c l v s u ∧ Passed c l v t w)) := by
  obtain ⟨u,w,log,left,right,bound,route⟩ := h.toStart.paired g.toStart sp link ls lt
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
  have endLeft := a.path h.entry
  have endRight := b.path g.entry
  rw [← a.trace b sp h.entry g.entry ((VerifyBlobKzgProofBatch.ARM64.Entrance.savedLink s).trans
    (link.trans (VerifyBlobKzgProofBatch.ARM64.Entrance.savedLink t).symm))] at endRight
  refine ⟨_,_,_,.scan p j.replay (j.branch.append endLeft),
    .scan q k.replay (k.branch.append endRight),?_,
    .inl ⟨a.done h.entry,b.done g.entry⟩⟩
  rw [← List.append_assoc,List.length_append,returnCost]
  omega

#print axioms Screen.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
