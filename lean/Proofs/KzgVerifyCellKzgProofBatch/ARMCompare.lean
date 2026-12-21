import Proofs.KzgVerifyCellKzgProofBatch.ARMGate

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.Kzg.BatchImages.ARM64
open Crypto.Kzg.BatchResult (required)
open CountChecks (Frame frame checks)
open Counts (Matches)

def beginChecks (s : State) := next (runDecoded (startCode .cell) s)

def expected (l : Layout) (s : State) : Frame :=
  ⟨frameMem s 96,(stack s).body,l.ptr,listCount s,s.status,
    l.settings,l.commitments.area.base,l.work + 8,l.result⟩

variable {l : Layout} {v : Input} {s : State}

theorem Entry.valid (h : Entry l v s) :
    CountChecks.Valid v (stack s).body l.ptr (expected l s) := by
  refine ⟨rfl,rfl,h.count,?_,h.space.valid.reads h.read⟩
  intro k
  exact h.contents.counts k

theorem Entry.beginChecks_effect (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity) :
    (beginChecks s).pc = s.pc + 88#64 ∧ CountChecks.frame (beginChecks s) = expected l s := by
  let u := runDecoded (startCode .cell) s
  obtain ⟨status,pc,sp,mem,settings,proofs,work,args⟩ :=
    start_effect .cell s h.frame.align h.frame.aligned h.frame.write h.frame.list
  change arguments s u .cell at args
  simp only [arguments] at args
  obtain ⟨keys,indices,cells,result,count⟩ := args
  change u.mem = _ at mem
  change u.pc = _ at pc
  change u.readReg64 .x24 = _ at work
  have cap : (capacity u).toNat = v.capacity := by
    rw [capacity,mem,work]
    exact h.cap
  have fit : CountFits (u.readReg64 .x26) := count.symm ▸ h.fits
  obtain ⟨pos,fr⟩ := next_effect u fit (by rw [count,h.count,cap]; exact space)
    (by rw [mem,work]; exact h.frame.scratch)
  change (next u).pc = _ ∧ CountChecks.frame (next u) = _
  rw [pos,pc,BitVec.add_assoc,fr]
  refine ⟨rfl,?_⟩
  change u.sp = _ at sp
  change u.readReg64 .x19 = _ at settings
  change u.status = _ at status
  change u.readReg64 .x23 = _ at proofs
  simp only [CountChecks.frame,expected,mem,sp,count,settings,h.settings,keys,h.keys,work,h.work,result,h.result,status]
  congr 1
  funext k
  cases k
  · exact cells.trans h.cells
  · exact proofs.trans h.proofs
  · exact indices.trans h.indices

def compared (s : State) := checks.run s.pc (beginChecks s)

theorem Entry.compare (h : Entry l v s) (space : required v.commitments.size ≤ v.capacity) :
    (compared s).1.pc = s.pc + (if Matches v then 124#64 else 1880#64) ∧
    CountChecks.frame (compared s).1 = expected l s ∧
    (compared s).2.length = Counts.reads v * 3 := by
  obtain ⟨pc,fr⟩ := h.beginChecks_effect space
  have valid : CountChecks.Valid v (stack s).body l.ptr (CountChecks.frame (beginChecks s)) := fr.symm ▸ h.valid
  have rule := CountChecks.rule v s.pc (stack s).body l.ptr
  obtain ⟨endPC,kept,len,_⟩ := rule.paired (s := beginChecks s) (t := beginChecks s) valid valid pc pc
  exact ⟨endPC,kept.trans fr,len⟩

#print axioms Entry.beginChecks_effect
#print axioms Entry.compare
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance
