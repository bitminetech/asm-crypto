import Proofs.KzgVerifyCellKzgProofBatch.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance

open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Kzg.BatchImages.RISCV64
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame frame checks)
open Counts (Matches)

def beginChecks (s : CPU) := next (execute (startCode .cell) s)

def expected (l : Layout) (s : CPU) : Frame :=
  ⟨stackMemory s,(stack s).body,l.ptr,listCount s,
    l.settings,l.commitments.area.base,l.work + 8,l.result⟩

variable {l : Layout} {v : Input} {s : CPU}

theorem Entry.valid (h : Entry l v s) :
    CountChecks.Valid v (stack s).body l.ptr (expected l s) := by
  refine ⟨rfl,rfl,h.count,?_⟩
  intro k
  exact h.contents.counts k

attribute [local irreducible] startCode next

theorem Entry.beginChecks_effect (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity) :
    (beginChecks s).pc = s.pc + 64#64 ∧ frame (beginChecks s) = expected l s := by
  let u := execute (startCode .cell) s
  obtain ⟨pc,sp,mem,settings,args⟩ :=
    start_effect .cell s
  change arguments s u .cell at args
  simp only [arguments] at args
  obtain ⟨keys,indices,cells,proofs,work,result,count⟩ := args
  change u.mem = _ at mem
  change u.pc = _ at pc
  have cap : (capacity u).toNat = v.capacity := by
    rw [capacity,mem,work]
    exact h.cap
  have fit : CountFits (u.reg 24) := count.symm ▸ h.fits
  obtain ⟨pos,fr⟩ := next_effect u fit (by rw [count,h.count,cap]; exact space)
  change (next u).pc = _ ∧ frame (next u) = _
  rw [pos,pc,BitVec.add_assoc,fr]
  refine ⟨rfl,?_⟩
  change u.reg 2 = _ at sp
  change u.reg 9 = _ at settings
  simp only [frame,expected,mem,sp,count,settings,h.settings,keys,h.keys,work,h.work,result,h.result]
  rw [Frame.mk.injEq]
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  funext k
  cases k
  · exact cells.trans h.cells
  · exact proofs.trans h.proofs
  · exact indices.trans h.indices

attribute [local irreducible] beginChecks

def compared (s : CPU) := checks.run s.pc (beginChecks s)

theorem Entry.compare (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity) :
    (compared s).1.pc = s.pc + (if Matches v then 88#64 else 1370#64) ∧
    frame (compared s).1 = expected l s ∧
    (compared s).2.length = Counts.reads v * 2 := by
  obtain ⟨pc,fr⟩ := h.beginChecks_effect space
  have valid : CountChecks.Valid v (stack s).body l.ptr (frame (beginChecks s)) := fr.symm ▸ h.valid
  have rule := CountChecks.rule v s.pc (stack s).body l.ptr
  obtain ⟨endPC,kept,len,_⟩ := rule.paired (s := beginChecks s) (t := beginChecks s) valid valid pc pc
  exact ⟨endPC,kept.trans fr,len⟩

#print axioms Entry.beginChecks_effect
#print axioms Entry.compare
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance
