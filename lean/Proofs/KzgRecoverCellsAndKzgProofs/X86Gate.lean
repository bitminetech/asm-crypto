import Proofs.KzgRecoverCellsAndKzgProofs.X86Range
import Proofs.KzgRecoverCellsAndKzgProofs.Counts

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate
open Crypto.Kzg.BatchImages.X86_64.Lengths
open Range
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (rd record)
open Crypto.HMACSHA256.X86_64 (rangeEvents localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

def offset : Route → BitVec 64
  | .mismatch => 1374
  | .few => 1394
  | .many => 1414
  | .proceed => 104

def first (s : Cpu) := execute (ops .receivedCells) s

def runChecks (s : Cpu) :=
  if (first s).rip = s.rip + 11#64 then run (first s) else first s

def rangeLog (s : Cpu) :=
  let t := execute low s
  rangeEvents low s ++ if t.rip = s.rip + 10#64 then rangeEvents high t else []

def trace (s : Cpu) :=
  rangeEvents (ops .receivedCells) s ++
    if (first s).rip = s.rip + 11#64 then rangeLog (first s) else []

structure Entry (v : Input) (base ptr : BitVec 64) (s : Cpu) : Prop where
  start : s.rip = base + 71#64
  pointer : s.regs.get .r12 = ptr
  actual : (value s .receivedCells).toNat = v.cells.size
  expected : (n s .receivedCells).toNat = v.indices.length
  live : s.ms = none
  dest : canonical (base + 1374#64) = true
  below : canonical (base + 1394#64) = true
  above : canonical (base + 1414#64) = true

variable {v : Input} {base ptr : BitVec 64} {s t : Cpu}

private theorem test (h : Entry v base ptr s) :
    value s .receivedCells = n s .receivedCells ↔ v.cells.size = v.indices.length := by
  rw [← BitVec.toNat_inj,h.actual,h.expected]

theorem first_effect (h : Entry v base ptr s) :
    (first s).rip = base + (if v.cells.size = v.indices.length then 82#64 else 1374#64) ∧
    count (first s) = v.indices.length ∧ (first s).mem = s.mem ∧ (first s).ms = none := by
  rw [first,effect s .receivedCells h.live (by rw [h.start,BitVec.add_assoc]; exact h.dest)]
  refine ⟨?_,?_,rfl,h.live⟩
  · simp only [test h,h.start,BitVec.add_assoc]
    split <;> rfl
  · exact h.expected

theorem result (h : Entry v base ptr s) :
    (runChecks s).rip = base + offset (route v) ∧ (runChecks s).mem = s.mem ∧ (runChecks s).ms = none := by
  obtain ⟨pc,len,mem,ok⟩ := first_effect h
  unfold runChecks route
  by_cases eq : v.cells.size = v.indices.length
  · rw [if_pos eq] at pc
    rw [if_pos (by rw [pc,h.start,BitVec.add_assoc]; rfl),if_pos eq]
    obtain ⟨landing,stable,live⟩ := run_effect _ _ pc ok h.below h.above
    rw [landing,len,stable,mem]
    refine ⟨?_,rfl,live⟩
    split <;> first | rfl | split <;> rfl
  · rw [if_neg eq] at pc
    rw [if_neg (by rw [pc,h.start]; bv_omega),if_neg eq]
    exact ⟨pc,mem,ok⟩

private theorem edges (s : Cpu) (live : s.ms = none) :
    rangeEvents low s = record s.rip low [[],[]] ∧
    rangeEvents high s = record s.rip high [[],[]] := by
  simp (config := {decide := true}) [low,high,rangeEvents,record,localAccesses,
    dataAccesses,operandAccess,step,Cpu.stopped,live,
    Cpu.setRip]

private theorem range_same (u w : Cpu) (p : u.rip = base + 82#64) (q : w.rip = base + 82#64)
    (len : count u = count w) (lu : u.ms = none) (lw : w.ms = none)
    (below : canonical (base + 1394#64) = true) :
    rangeLog u = rangeLog w := by
  obtain ⟨pu,nu,_,ku⟩ := low_effect u lu (by rw [p,BitVec.add_assoc]; exact below)
  obtain ⟨pw,nw,_,kw⟩ := low_effect w lw (by rw [q,BitVec.add_assoc]; exact below)
  dsimp only [rangeLog]
  rw [(edges u lu).1,(edges w lw).1,(edges (execute low u) ku).2,(edges (execute low w) kw).2,
    pu,pw,len,p,q]

theorem paired (hs : Entry v base ptr s) (ht : Entry v base ptr t) :
    trace s = trace t ∧ (runChecks s).rip = (runChecks t).rip ∧
    (trace s).length ≤ 6 := by
  obtain ⟨ps,ns,_,ls⟩ := first_effect hs
  obtain ⟨pt,nt,_,lt⟩ := first_effect ht
  refine ⟨?_,(result hs).1.trans (result ht).1.symm,?_⟩
  · have firstEq := same_trace s t .receivedCells hs.live ht.live
      (hs.start.trans ht.start.symm) (hs.pointer.trans ht.pointer.symm)
    unfold trace
    rw [firstEq,ps,pt,hs.start,ht.start]
    by_cases same : v.cells.size = v.indices.length
    · rw [if_pos same] at ps pt ⊢
      rw [range_same _ _ ps pt (ns.trans nt.symm) ls lt hs.below]
    · rw [if_neg same,if_neg (by bv_omega),if_neg (by bv_omega)]
  · dsimp only [trace,rangeLog]
    split
    · split <;> first | exact (by decide : 6 ≤ 6) | exact (by decide : 4 ≤ 6)
    · exact (by decide : 2 ≤ 6)

#print axioms result
#print axioms paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Gate
