import Proofs.KzgVerifyCellKzgProofBatch.X86Gate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance

open X86
open Crypto.Poly1305.X86_64 (execute_append caller_enter_execution enteredCaller move_effect
  load_word_effect save_word_effect)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView_read64)
open Crypto.Kzg.BatchImages.X86_64
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame frame checks)
open Counts (Matches)

def beginChecks (s : Cpu) := next (execute (startCode .cell) s)

def expected (l : Layout) (s : Cpu) : Frame :=
  ⟨stackMemory .cell s,(stack s).body,l.ptr,listCount s,s.ms,s.flags.df,
    l.settings,l.commitments.area.base,l.work + 8⟩

variable {l : Layout} {v : Input} {s : Cpu}

theorem Entry.valid (h : Entry l v s) :
    CountChecks.Valid v (stack s).body l.ptr (expected l s) := by
  refine ⟨rfl,rfl,h.count,?_,h.live⟩
  intro k
  change ((stackMemory .cell s).readSize .q (l.ptr k + 16)).toNat = _
  rw [byteView_read64]
  exact h.contents.counts k

theorem Entry.beginChecks_effect (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity) :
    (beginChecks s).rip = s.rip + 71#64 ∧ frame (beginChecks s) = expected l s := by
  let u := execute (startCode .cell) s
  obtain ⟨ok,pc,sp,mem,settings,args⟩ :=
    start_effect .cell s h.live
  change arguments s u .cell at args
  simp only [arguments] at args
  obtain ⟨work,count,keys,indices,cells,proofs⟩ := args
  change u.mem = _ at mem
  change u.rip = _ at pc
  have cap : (capacity u).toNat = v.capacity := by
    rw [capacity,mem,work]
    exact h.cap
  have fit : CountFits (u.regs.get .rax) := count.symm ▸ h.fits
  obtain ⟨pos,fr⟩ := next_effect u fit (by rw [count,h.count,cap]; exact space) ok
    (by rw [pc,BitVec.add_assoc]; exact h.target)
  change (next u).rip = _ ∧ frame (next u) = _
  rw [pos,pc,BitVec.add_assoc,fr]
  refine ⟨rfl,?_⟩
  change u.regs.get .rsp = _ at sp
  change u.regs.get .rbx = _ at settings
  change u.ms = _ at ok
  rw [body] at sp
  have direction : u.flags.df = s.flags.df := by
    unfold u startCode
    rw [execute_append,caller_enter_execution _ _ _ h.live]
    have hp : (enteredCaller s (locals .cell) (subWidth .cell)).ms = none := h.live
    have df : (enteredCaller s (locals .cell) (subWidth .cell)).flags.df = s.flags.df := rfl
    generalize enteredCaller s (locals .cell) (subWidth .cell) = t at hp df ⊢
    simp (config := {decide := true}) [captureArgs,copies,execute,move_effect,load_word_effect,
      save_word_effect,hp,df]
  simp only [frame,expected,mem,sp,count,settings,h.settings,keys,h.keys,work,h.work,ok,h.live,direction]
  congr 1
  funext k
  cases k
  · exact cells.trans h.cells
  · exact proofs.trans h.proofs
  · exact indices.trans h.indices

def compared (s : Cpu) := checks.run s.rip (beginChecks s)

theorem Entry.compare (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity)
    (target : canonical (s.rip + 2352#64) = true) :
    (compared s).1.rip = s.rip + (if Matches v then 102#64 else 2352#64) ∧
    frame (compared s).1 = expected l s ∧
    (compared s).2.length = Counts.reads v * 2 := by
  obtain ⟨pc,fr⟩ := h.beginChecks_effect space
  have valid : CountChecks.Valid v (stack s).body l.ptr (frame (beginChecks s)) := fr.symm ▸ h.valid
  have rule := CountChecks.rule v s.rip (stack s).body l.ptr target
  obtain ⟨endPC,kept,len,_⟩ := rule.paired (s := beginChecks s) (t := beginChecks s) valid valid pc pc
  exact ⟨endPC,kept.trans fr,len⟩

#print axioms Entry.beginChecks_effect
#print axioms Entry.compare
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
