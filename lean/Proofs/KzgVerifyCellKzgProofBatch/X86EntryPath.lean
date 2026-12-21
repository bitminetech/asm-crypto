import Proofs.KzgVerifyCellKzgProofBatch.X86Early

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages.X86_64 (shortRun beforeLeave report cellJump leave)
open Crypto.Kzg.BatchResult (required)
open X86
open Crypto.HMACSHA256.X86_64 (rangeEvents PermittedAccesses)
open Crypto.Kzg.BatchImages.IndexCheck.X86_64 (site target)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

/-- Access conditions for the blocks reached before the first callee. -/
structure Start (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop where
  entry : Entry l v s
  loaded : Loaded c s
  small : v.capacity < required v.commitments.size → ExitGrants c true (guarded s)
  counts : required v.commitments.size ≤ v.capacity → Grants c s
  bad : required v.commitments.size ≤ v.capacity → ¬ Counts.Matches v →
    ExitGrants c false (compared s).1
  pointers : required v.commitments.size ≤ v.capacity → Counts.Matches v →
    Allowed c .pointers (compared s).1
  destination : canonical (target (.cell v) c.base) = true
  push : required v.commitments.size ≤ v.capacity → Counts.Matches v →
    PermittedAccesses c.auth (beforeCall s) (Calls.call (site (.cell v))) (Calls.callPush (beforeCall s))

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu}

theorem Start.dispatch (h : Start c l v s) (space : required v.commitments.size ≤ v.capacity)
    (ok : Counts.Matches v) : Dispatch c l v s :=
  ⟨h.entry,h.loaded,space,ok,h.counts space,h.pointers space ok,h.destination,h.push space ok⟩

private theorem size (code : List Instr) (s : Cpu) :
    (rangeEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [rangeEvents,List.length_cons,ih]

private theorem frontLength (s : Cpu) : (front s).length = 20 := by
  rw [front,List.length_append,size,size]
  rfl

private theorem screenLength (h : Start c l v s) (space : required v.commitments.size ≤ v.capacity) :
    (Entrance.screen s).length ≤ 27 := by
  have n := (h.entry.compare space (by rw [h.loaded.pc]; exact c.mismatch)).2.2
  rw [Entrance.screen,List.length_append,List.length_append,frontLength,size,List.length_singleton,n]
  have bound : Counts.reads v ≤ 3 := by
    unfold Counts.reads
    split <;> first | decide | split <;> decide
  omega

theorem short_eq (s : Cpu) : finish true (guarded s) = shortRun .cell s := by
  have eq (t : Cpu) : mark true t = X86.step cellJump (report t) := by
    simp only [mark,failure,if_true,code,report,Crypto.ChaCha20.X86_64.execute,List.foldl_cons,List.foldl_nil]
  simp only [finish,eq,shortRun,beforeLeave,guarded,started]
theorem bad_eq (s : Cpu) : finish false (compared s).1 = mismatchRun s := by
  simp only [finish,mark,failure,Bool.false_eq_true,if_false,code,mismatchRun,CountChecks.restore]

attribute [local irreducible] compared guarded shortRun mismatchRun

theorem Start.paired (h : Start c l v s) (g : Start c l v t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u w log, Path c s log u ∧ Path c t log w ∧ log.length ≤ 38 ∧
      ((Stopped s u v ∧ Stopped t w v) ∨
        (Dispatch c l v s ∧ Dispatch c l v t ∧ u = invoked s v ∧ w = invoked t v)) := by
  have pc := h.loaded.pc.trans g.loaded.pc.symm
  rcases Nat.lt_or_ge v.capacity (required v.commitments.size) with small | space
  · obtain ⟨a,b⟩ := h.loaded.short h.entry small
    obtain ⟨d,e⟩ := g.loaded.short g.entry small
    have left := a.append (b.path (keep a h.loaded.image) (h.small small))
    have right := d.append (e.path (keep d g.loaded.image) (g.small small))
    have eq := b.trace e sp (h.small small).target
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
  have can : canonical (s.rip + 2352#64) = true := by rw [h.loaded.pc]; exact c.mismatch
  obtain ⟨a,b⟩ := h.loaded.mismatchPath h.entry space matched (h.counts space)
  obtain ⟨d,e⟩ := g.loaded.mismatchPath g.entry space matched (g.counts space)
  have left := a.append (b.path (keep a h.loaded.image) (h.bad space matched))
  have right := d.append (e.path (keep d g.loaded.image) (g.bad space matched))
  have eq := b.trace e sp (h.bad space matched).target
  rw [bad_eq] at left
  rw [bad_eq,← eq,← h.entry.screenTrace g.entry pc sp space can] at right
  refine ⟨_,_,_,left,right,?_,.inl ⟨h.entry.mismatch space matched can,
    g.entry.mismatch space matched (by rwa [← pc])⟩⟩
  have bound := screenLength h space
  rw [List.length_append,finishCost]
  omega

#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks
