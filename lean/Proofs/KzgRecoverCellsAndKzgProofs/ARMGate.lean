import Proofs.KzgRecoverCellsAndKzgProofs.ARMRange
import Proofs.KzgRecoverCellsAndKzgProofs.Counts

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate
open Crypto.Kzg.BatchImages.ARM64.Lengths
open Range
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

def offset : Route → BitVec 64
  | .mismatch => 1136
  | .few => 1168
  | .many => 1200
  | .proceed => 108

def first (s : State) := runDecoded (ops .receivedCells) s

def runChecks (s : State) :=
  if (first s).pc = s.pc + 12#64 then run (first s) else first s

def rangeLog (s : State) :=
  let t := runDecoded low s
  decodedEvents low s ++ if t.pc = s.pc + 8#64 then decodedEvents high t else []

def trace (s : State) :=
  decodedEvents (ops .receivedCells) s ++
    if (first s).pc = s.pc + 12#64 then rangeLog (first s) else []

structure Entry (v : Input) (base ptr : BitVec 64) (s : State) : Prop where
  start : s.pc = base + 80#64
  pointer : s.readReg64 .x21 = ptr
  actual : (value s .receivedCells).toNat = v.cells.size
  expected : (n s .receivedCells).toNat = v.indices.length
  read : s.mem.canRead (s.readReg64 .x21 + 16) 8 = true

variable {v : Input} {base ptr : BitVec 64} {s t : State}

private theorem test (h : Entry v base ptr s) :
    value s .receivedCells = n s .receivedCells ↔ v.cells.size = v.indices.length := by
  rw [← BitVec.toNat_inj,h.actual,h.expected]

theorem first_effect (h : Entry v base ptr s) :
    (first s).pc = base + (if v.cells.size = v.indices.length then 92#64 else 1136#64) ∧
    count (first s) = v.indices.length ∧ (first s).mem = s.mem ∧ (first s).sp = s.sp ∧ (first s).status = s.status := by
  rw [first,effect s .receivedCells h.read]
  refine ⟨?_,?_,rfl,rfl,rfl⟩
  · simp only [test h,h.start,BitVec.add_assoc]
    split <;> rfl
  · exact h.expected

theorem result (h : Entry v base ptr s) :
    (runChecks s).pc = base + offset (route v) ∧ (runChecks s).mem = s.mem ∧ (runChecks s).status = s.status := by
  obtain ⟨pc,len,mem,_,ok⟩ := first_effect h
  unfold runChecks route
  by_cases eq : v.cells.size = v.indices.length
  · rw [if_pos eq] at pc
    rw [if_pos (by rw [pc,h.start,BitVec.add_assoc]; rfl),if_pos eq]
    obtain ⟨landing,stable,live⟩ := run_effect _ _ pc
    rw [landing,len,stable,mem]
    refine ⟨?_,rfl,live.trans ok⟩
    split <;> first | rfl | split <;> rfl
  · rw [if_neg eq] at pc
    rw [if_neg (by rw [pc,h.start]; bv_omega),if_neg eq]
    exact ⟨pc,mem,ok⟩

private theorem edges (s : State) :
    decodedEvents low s = observations s.pc s.sp (runDecoded low s).pc [[]] ∧
    decodedEvents high s = observations s.pc s.sp (runDecoded high s).pc [[]] ∧
    (runDecoded low s).sp = s.sp := by
  simp (config := {decide := true}) [low,high,decodedEvents,instructionObservation,
    dataAccesses,observations,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.advancePC,State.setPC,State.setPState]
  all_goals split <;> split <;> exact ⟨rfl,rfl,rfl⟩

private theorem range_same (u w : State) (p : u.pc = base + 92#64) (q : w.pc = base + 92#64)
    (len : count u = count w) (sp : u.sp = w.sp) :
    rangeLog u = rangeLog w := by
  obtain ⟨pu,nu,_⟩ := low_effect u
  obtain ⟨pw,nw,_⟩ := low_effect w
  dsimp only [rangeLog]
  rw [(edges u).1,(edges w).1,(edges (runDecoded low u)).2.1,(edges (runDecoded low w)).2.1,
    (edges u).2.2,(edges w).2.2,(high_effect _).1,(high_effect (runDecoded low w)).1,nu,nw,
    pu,pw,len,p,q,sp]

theorem paired (hs : Entry v base ptr s) (ht : Entry v base ptr t) (sp : s.sp = t.sp) :
    trace s = trace t ∧ (runChecks s).pc = (runChecks t).pc ∧
    (trace s).length ≤ 7 := by
  obtain ⟨ps,ns,_,ss,_⟩ := first_effect hs
  obtain ⟨pt,nt,_,st,_⟩ := first_effect ht
  refine ⟨?_,(result hs).1.trans (result ht).1.symm,?_⟩
  · have firstEq := same_trace s t .receivedCells hs.read ht.read
      (hs.start.trans ht.start.symm) sp (hs.pointer.trans ht.pointer.symm) ((test hs).trans (test ht).symm)
    unfold trace
    rw [firstEq,ps,pt,hs.start,ht.start]
    by_cases same : v.cells.size = v.indices.length
    · rw [if_pos same] at ps pt ⊢
      rw [range_same _ _ ps pt (ns.trans nt.symm) (ss.trans (sp.trans st.symm))]
    · rw [if_neg same,if_neg (by bv_omega),if_neg (by bv_omega)]
  · dsimp only [trace,rangeLog]
    split
    · split <;> first | exact (by decide : 7 ≤ 7) | exact (by decide : 5 ≤ 7)
    · exact (by decide : 3 ≤ 7)

#print axioms result
#print axioms paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate
