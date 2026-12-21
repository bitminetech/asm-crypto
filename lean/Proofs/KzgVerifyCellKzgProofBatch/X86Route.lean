import Proofs.KzgVerifyCellKzgProofBatch.X86Child

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame)
open Crypto.BlsMillerLoop (Unchanged)

def Stopped (s t : Cpu) (v : Input) : Prop :=
  let m := stackMemory .cell s
  reference v = (t.regs.get .rax,none) ∧
  t.ms = none ∧ t.regs.get .rsp = s.regs.get .rsp + 8 ∧
  t.rip = m.readSize .q (s.regs.get .rsp) ∧ t.mem = m ∧
  ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) =
    m.readSize .q (s.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

def mismatchRun (s : Cpu) :=
  execute (leave .cell) (CountChecks.restore (compared s).1)

variable {l : Layout} {v : Input} {s t : Cpu}

theorem Stopped.unchanged (done : Stopped s t v) (h : Entry l v s) :
    Unchanged (byteView s.mem) (byteView t.mem) l.out ∧
    Unchanged (byteView s.mem) (byteView t.mem) (l.scratch v) ∧
    ∀ i, Unchanged (byteView s.mem) (byteView t.mem) (l.source i) := by
  rw [done.2.2.2.2.1]
  exact h.space.unpublished (spilled h.space.room)

attribute [local irreducible] beginChecks CountChecks.restore

theorem Entry.mismatch (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity)
    (bad : ¬ Counts.Matches v) (target : canonical (s.rip + 2352#64) = true) :
    Stopped s (mismatchRun s) v := by
  obtain ⟨pc,fr⟩ := h.beginChecks_effect space
  have valid : CountChecks.Valid v (stack s).body l.ptr (CountChecks.frame (beginChecks s)) :=
    fr.symm ▸ h.valid
  unfold mismatchRun compared
  generalize beginChecks s = u at pc fr valid ⊢
  have sp : u.regs.get .rsp = (stack s).body := congrArg Frame.stack fr
  have mem : u.mem = stackMemory .cell s := congrArg Frame.mem fr
  have fb : u.regs.get .rsp + locals .cell = s.regs.get .rsp - 48#64 := by
    rw [sp]
    change s.regs.get .rsp - 248#64 + 200#64 = _
    bv_omega
  obtain ⟨_,ref,live,_,stk,ret,memory,regs⟩ := CountChecks.returned v s.rip _ _ u valid pc space bad
    target h.jump (by rw [mem,fb,BitVec.sub_add_cancel]; exact h.link)
  rw [fb] at stk
  rw [fb,mem,BitVec.sub_add_cancel] at ret
  rw [fb,mem] at regs
  exact ⟨ref,live,stk.trans (by bv_omega),ret,memory.trans mem,regs⟩

theorem Entry.route (h : Entry l v s) (target : canonical (s.rip + 2352#64) = true) :
    (v.capacity < required v.commitments.size ∧ Stopped s (shortRun .cell s) v) ∨
    (required v.commitments.size ≤ v.capacity ∧ ¬ Counts.Matches v ∧ Stopped s (mismatchRun s) v) ∨
    Prepared l v s (beforeCall s) := by
  rcases Nat.lt_or_ge v.capacity (required v.commitments.size) with small | space
  · exact .inl ⟨small,(h.short small).2⟩
  by_cases same : Counts.Matches v
  · exact .inr (.inr (h.prepare space same target))
  · exact .inr (.inl ⟨space,same,h.mismatch space same target⟩)

#print axioms Stopped.unchanged
#print axioms Entry.route
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance
