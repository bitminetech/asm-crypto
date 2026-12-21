import Proofs.KzgVerifyCellKzgProofBatch.RISCVStartTrace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance

open Crypto.Kzg.BatchImages.RISCV64 (startCode start_effect guardPC listCount)
open Crypto.Kzg.BatchResult (required)
open CountChecks (checks)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

def started (s : CPU) := (execute (startCode .cell) s)
def guarded (s : CPU) := execute guardOps (started s)
def front (s : CPU) :=
  observations (startCode .cell) s ++ observations guardOps (started s)
def screen (s : CPU) :=
  front s ++ observations [advance] (guarded s) ++ (compared s).2

variable {l : Layout} {v : Input} {s t : CPU}

private theorem args (h : Entry l v s) :
    (started s).pc = s.pc + guardPC .cell ∧ (started s).reg 22 = l.work := by
  obtain ⟨pos,_,_,_,rest⟩ :=
    start_effect .cell s
  exact ⟨pos,rest.2.2.2.2.1.trans h.work⟩

attribute [local irreducible] beginChecks

theorem Entry.frontTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) : front s = front t := by
  obtain ⟨a,b⟩ := args h
  obtain ⟨j,k⟩ := args g
  rw [front,front,h.startTrace g pc sp]
  have pos := a.trans ((congrArg (· + guardPC .cell) pc).trans j.symm)
  rw [guard_same _ _ pos (b.trans k.symm)]

private theorem advanceTrace (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity) :
    observations [advance] (guarded s) =
      [[.fetch (s.pc + 62#64) 2]] := by
  obtain ⟨pc,_,mem,_,rest⟩ := start_effect .cell s
  have count : (started s).reg 24 = listCount s := rest.2.2.2.2.2.2
  have cap : (capacity (started s)).toNat = v.capacity := by
    change ((execute (startCode .cell) s).mem.read64 ((execute (startCode .cell) s).reg 22)).toNat = _
    rw [mem,rest.2.2.2.2.1]
    exact h.cap
  have fit : CountFits ((started s).reg 24) := count.symm ▸ h.fits
  have pos := (args h).1
  have addr : (guarded s).pc = s.pc + 62#64 := by
    rw [guarded,guard_effect _ fit]
    simp only [checked,pos,count,h.count,cap,if_neg (Nat.not_lt_of_le space),BitVec.add_assoc]
    rfl
  change [[Crypto.RISCV64.Access.fetch (guarded s).pc 2]] = _
  rw [addr]

theorem Entry.screenTrace (h : Entry l v s) (g : Entry l v t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (space : required v.commitments.size ≤ v.capacity) :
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
  have rule := CountChecks.rule v s.pc (stack s).body l.ptr
  have eq := (rule.paired (s := beginChecks s) (t := beginChecks t) left right p q).2.2.2
  rw [screen,screen,h.frontTrace g pc sp,advanceTrace h space,advanceTrace g space,
    compared,compared,eq,pc]

#print axioms Entry.frontTrace
#print axioms Entry.screenTrace
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance
