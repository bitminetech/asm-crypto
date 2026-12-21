import Proofs.KzgVerifyCellKzgProofBatch.X86StartTrace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance

open Crypto.Kzg.BatchImages.X86_64 (startCode start_effect guardPC listCount)
open Crypto.Kzg.BatchResult (required)
open CountChecks (checks)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def started (s : Cpu) := (execute (startCode .cell) s)
def guarded (s : Cpu) := execute guardOps (started s)
def front (s : Cpu) :=
  rangeEvents (startCode .cell) s ++ rangeEvents guardOps (started s)
def screen (s : Cpu) :=
  front s ++ rangeEvents [advance] (guarded s) ++ (compared s).2

variable {l : Layout} {v : Input} {s t : Cpu}

private theorem args (h : Entry l v s) :
    (started s).rip = s.rip + guardPC .cell ∧ (started s).regs.get .r15 = l.work ∧ (started s).ms = none := by
  obtain ⟨ok,pos,_,_,_,rest⟩ :=
    start_effect .cell s h.live
  exact ⟨pos,rest.1.trans h.work,ok⟩

attribute [local irreducible] beginChecks

theorem Entry.frontTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) : front s = front t := by
  obtain ⟨a,b,ok⟩ := args h
  obtain ⟨j,k,live⟩ := args g
  rw [front,front,h.startTrace g pc sp]
  have pos := a.trans ((congrArg (· + guardPC .cell) pc).trans j.symm)
  rw [guard_same _ _ ok live pos (b.trans k.symm)]

private theorem advanceTrace (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity) :
    rangeEvents [advance] (guarded s) =
      [(s.rip + 67#64,advance,[])] := by
  obtain ⟨pc,_,live⟩ := args h
  have count : (started s).regs.get .rax = listCount s :=
    (start_effect .cell s h.live).2.2.2.2.2.2.1
  have cap : (capacity (started s)).toNat = v.capacity := by
    obtain ⟨_,_,_,mem,_,rest⟩ := start_effect .cell s h.live
    unfold capacity
    change ((execute (startCode .cell) s).mem.readSize .q ((execute (startCode .cell) s).regs.get .r15)).toNat = _
    rw [mem,rest.1]
    exact h.cap
  have fit : CountFits ((started s).regs.get .rax) := count.symm ▸ h.fits
  have pos := (guard_effect (started s) live fit (by rw [pc,BitVec.add_assoc]; exact h.target)).1
  rw [pc,count,h.count,cap,if_neg (Nat.not_lt_of_le space),BitVec.add_assoc] at pos
  change (guarded s).rip = s.rip + 67#64 at pos
  simp [rangeEvents,advance,localAccesses,dataAccesses,operandAccess,pos]

theorem Entry.screenTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (space : required v.commitments.size ≤ v.capacity) (target : canonical (s.rip + 2352#64) = true) :
    screen s = screen t := by
  have stk : stack s = stack t := by simp only [stack,sp]
  obtain ⟨p,f⟩ := h.beginChecks_effect space
  obtain ⟨q,d⟩ := g.beginChecks_effect space
  have left : CountChecks.Valid v (stack s).body l.ptr (CountChecks.frame (beginChecks s)) :=
    f.symm ▸ h.valid
  have right : CountChecks.Valid v (stack t).body l.ptr (CountChecks.frame (beginChecks t)) :=
    d.symm ▸ g.valid
  rw [← stk] at right
  rw [← pc] at q
  have rule := CountChecks.rule v s.rip (stack s).body l.ptr target
  have eq := (rule.paired (s := beginChecks s) (t := beginChecks t) left right p q).2.2.2
  rw [screen,screen,h.frontTrace g pc sp,advanceTrace h space,advanceTrace g space,
    compared,compared,eq,pc]

#print axioms Entry.frontTrace
#print axioms Entry.screenTrace
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
