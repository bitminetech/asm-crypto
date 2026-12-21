import Proofs.KzgVerifyCellKzgProofBatch.RISCVChild

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 780000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute frameSlotAddress savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame)
open Crypto.BlsMillerLoop (Unchanged)

def Stopped (s t : CPU) (v : Input) : Prop :=
  let m := stackMemory s
  reference v = (t.reg 10,none) ∧
  t.reg 2 = s.reg 2 ∧ t.pc = m.read64 (s.reg 2 - 112#64) &&& ~~~(1#64) ∧
  t.mem = m ∧ ∀ slot ∈ frameSlots, t.reg slot.register =
    m.read64 (reservedStack s (locals .cell) + savedOffset (locals .cell) slot)

def mismatchRun (s : CPU) :=
  execute (leave .cell) (CountChecks.restore (compared s).1)

variable {l : Layout} {v : Input} {s t : CPU}

theorem Stopped.unchanged (done : Stopped s t v) (h : Entry l v s) :
    Unchanged s.mem t.mem l.out ∧
    Unchanged s.mem t.mem (l.scratch v) ∧
    ∀ i, Unchanged s.mem t.mem (l.source i) := by
  rw [done.2.2.2.1]
  exact h.space.unpublished (saved h.space.room)

attribute [local irreducible] beginChecks CountChecks.restore

theorem Entry.mismatch (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity)
    (bad : ¬ Counts.Matches v) :
    Stopped s (mismatchRun s) v := by
  obtain ⟨pc,fr⟩ := h.beginChecks_effect space
  have valid : CountChecks.Valid v (stack s).body l.ptr (CountChecks.frame (beginChecks s)) :=
    fr.symm ▸ h.valid
  unfold mismatchRun compared
  generalize beginChecks s = u at pc fr valid ⊢
  have sp : u.reg 2 = (stack s).body := congrArg Frame.stack fr
  have mem : u.mem = stackMemory s := congrArg Frame.mem fr
  obtain ⟨_,ref,stk,ret,memory,regs⟩ := CountChecks.returned v s.pc _ _ u valid pc space bad
  generalize execute (leave .cell) (CountChecks.restore (CountChecks.checks.run s.pc u).1) = out at ref stk ret memory regs ⊢
  have fb : u.reg 2 + BitVec.ofNat 64 (locals .cell) = s.reg 2 - 112#64 := by
    rw [sp]
    change s.reg 2 - 288#64 + 176#64 = _
    bv_omega
  rw [fb,mem] at ret
  have body : (stack s).body = reservedStack s (locals .cell) := rfl
  have back : (stack s).body + BitVec.ofNat 64 (locals .cell + 112) = s.reg 2 :=
    BitVec.sub_add_cancel (s.reg 2) 288#64
  rw [sp,back] at stk
  have sp2 : u.reg 2#5 = reservedStack s (locals .cell) := sp.trans body
  simp only [frameSlotAddress,mem,sp2] at regs
  exact ⟨ref,stk,ret,memory.trans mem,regs⟩

theorem Entry.route (h : Entry l v s) :
    (v.capacity < required v.commitments.size ∧ Stopped s (shortRun .cell s) v) ∨
    (required v.commitments.size ≤ v.capacity ∧ ¬ Counts.Matches v ∧ Stopped s (mismatchRun s) v) ∨
    Prepared l v s (beforeCall s) := by
  rcases Nat.lt_or_ge v.capacity (required v.commitments.size) with small | space
  · exact .inl ⟨small,(h.short small).2⟩
  by_cases same : Counts.Matches v
  · exact .inr (.inr (h.prepare space same))
  · exact .inr (.inl ⟨space,same,h.mismatch space same⟩)

#print axioms Stopped.unchanged
#print axioms Entry.route
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance
