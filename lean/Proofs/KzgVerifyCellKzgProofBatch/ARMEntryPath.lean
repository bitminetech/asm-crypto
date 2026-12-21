import Proofs.KzgVerifyCellKzgProofBatch.ARMEarly

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.ARM64 (shortRun beforeLeave report cellJump leave)
open Crypto.Kzg.BatchResult (required)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)

/-- Access conditions for the blocks reached before the first callee. -/
structure Start (c : Context) (l : Layout) (v : Input) (s : State) : Prop where
  entry : Entry l v s
  loaded : Loaded c s

variable {c : Context} {l : Layout} {v : Input} {s t : State}

theorem Start.dispatch (h : Start c l v s) (space : required v.commitments.size ≤ v.capacity)
    (ok : Counts.Matches v) : Dispatch c l v s :=
  ⟨h.entry,h.loaded,space,ok⟩

private theorem size (code : List Instr) (s : State) :
    (decodedEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [decodedEvents,List.length_cons,ih]

private theorem frontLength (s : State) : (front s).length = 21 := by
  rw [front,List.length_append,size,size]
  rfl

private theorem screenLength (h : Start c l v s) (space : required v.commitments.size ≤ v.capacity) :
    (Entrance.screen s).length ≤ 31 := by
  have n := (h.entry.compare space).2.2
  rw [Entrance.screen,List.length_append,List.length_append,frontLength,size,List.length_singleton,n]
  have bound : Counts.reads v ≤ 3 := by
    unfold Counts.reads
    split <;> first | decide | split <;> decide
  omega

theorem short_eq (s : State) : finish true (guarded s) = shortRun .cell s := by
  have eq (t : State) : mark true t = runDecoded [cellJump] (report t) := by
    simp only [mark,failure,if_true,code,report,runDecoded]
  simp only [finish,eq,shortRun,beforeLeave,guarded,started]
theorem bad_eq (s : State) : finish false (compared s).1 = mismatchRun s := by
  simp only [finish,mark,failure,Bool.false_eq_true,if_false,code,mismatchRun,CountChecks.restore]

attribute [local irreducible] compared guarded shortRun mismatchRun

theorem Start.paired (h : Start c l v s) (g : Start c l v t)
    (sp : s.sp = t.sp)
    (ret : (frameMem s 96).read64 (s.sp - 96#64 + 8#64) =
      (frameMem t 96).read64 (t.sp - 96#64 + 8#64)) :
    ∃ u w log, Path c s log u ∧ Path c t log w ∧ log.length ≤ 42 ∧
      ((Stopped s u v ∧ Stopped t w v) ∨
        (Dispatch c l v s ∧ Dispatch c l v t ∧ u = invoked s v ∧ w = invoked t v)) := by
  have pc := h.loaded.pc.trans g.loaded.pc.symm
  rcases Nat.lt_or_ge v.capacity (required v.commitments.size) with small | space
  · obtain ⟨a,b⟩ := h.loaded.short h.entry small
    obtain ⟨d,e⟩ := g.loaded.short g.entry small
    have left := a.append (b.path (keep a h.loaded.image) h.entry)
    have right := d.append (e.path (keep d g.loaded.image) g.entry)
    have eq := b.trace e sp h.entry g.entry ret
    rw [short_eq] at left
    rw [short_eq,← eq,← h.entry.frontTrace g.entry pc sp] at right
    refine ⟨_,_,_,left,right,?_,.inl ⟨(h.entry.short small).2,(g.entry.short small).2⟩⟩
    rw [List.length_append,frontLength,finishCost]
    decide
  by_cases matched : Counts.Matches v
  · have left := h.dispatch space matched
    have right := g.dispatch space matched
    obtain ⟨log,a,b,len⟩ := left.paired right sp
    exact ⟨_,_,log,a,b,by omega,.inr ⟨left,right,rfl,rfl⟩⟩
  obtain ⟨a,b⟩ := h.loaded.mismatchPath h.entry space matched
  obtain ⟨d,e⟩ := g.loaded.mismatchPath g.entry space matched
  have left := a.append (b.path (keep a h.loaded.image) h.entry)
  have right := d.append (e.path (keep d g.loaded.image) g.entry)
  have eq := b.trace e sp h.entry g.entry ret
  rw [bad_eq] at left
  rw [bad_eq,← eq,← h.entry.screenTrace g.entry pc sp space] at right
  refine ⟨_,_,_,left,right,?_,.inl ⟨h.entry.mismatch space matched,
    g.entry.mismatch space matched⟩⟩
  have bound := screenLength h space
  rw [List.length_append,finishCost]
  omega

#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
