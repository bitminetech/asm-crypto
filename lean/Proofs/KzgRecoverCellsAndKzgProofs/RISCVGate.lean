import Proofs.KzgRecoverCellsAndKzgProofs.RISCVRange
import Proofs.KzgRecoverCellsAndKzgProofs.Counts

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate
open Crypto.Kzg.BatchImages.RISCV64.Lengths
open Range
open Crypto.RISCV64 (CPU Instruction Access)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (li ins br lift)

def offset : Route → BitVec 64
  | .mismatch => 1166
  | .few => 1198
  | .many => 1230
  | .proceed => 88

def first (s : CPU) := execute (ops .receivedCells) s

def runChecks (s : CPU) :=
  if (first s).pc = s.pc + 8#64 then run (first s) else first s

def rangeLog (s : CPU) :=
  let t := execute low s
  observations low s ++ if t.pc = s.pc + 8#64 then observations high t else []

def trace (s : CPU) :=
  observations (ops .receivedCells) s ++
    if (first s).pc = s.pc + 8#64 then rangeLog (first s) else []

structure Entry (v : Input) (base ptr : BitVec 64) (s : CPU) : Prop where
  start : s.pc = base + 64#64
  pointer : s.reg 19 = ptr
  actual : (value s .receivedCells).toNat = v.cells.size
  expected : (n s .receivedCells).toNat = v.indices.length

variable {v : Input} {base ptr : BitVec 64} {s t : CPU}

private theorem test (h : Entry v base ptr s) :
    value s .receivedCells = n s .receivedCells ↔ v.cells.size = v.indices.length := by
  rw [← BitVec.toNat_inj,h.actual,h.expected]

theorem first_effect (h : Entry v base ptr s) :
    (first s).pc = base + (if v.cells.size = v.indices.length then 72#64 else 1166#64) ∧
    count (first s) = v.indices.length ∧ (first s).mem = s.mem := by
  rw [first,effect s .receivedCells]
  refine ⟨?_,?_,rfl⟩
  · simp only [test h,h.start,BitVec.add_assoc]
    split <;> rfl
  · simpa (config := {decide := true}) [count,CPU.reg,CPU.put,n,site] using h.expected

theorem result (h : Entry v base ptr s) :
    (runChecks s).pc = base + offset (route v) ∧ (runChecks s).mem = s.mem := by
  obtain ⟨pc,len,mem⟩ := first_effect h
  unfold runChecks route
  by_cases eq : v.cells.size = v.indices.length
  · rw [if_pos eq] at pc
    rw [if_pos (by rw [pc,h.start,BitVec.add_assoc]; rfl),if_pos eq]
    obtain ⟨landing,stable⟩ := run_effect _ _ pc
    rw [landing,len,stable,mem]
    refine ⟨?_,rfl⟩
    split <;> first | rfl | split <;> rfl
  · rw [if_neg eq] at pc
    rw [if_neg (by rw [pc,h.start]; bv_omega),if_neg eq]
    exact ⟨pc,mem⟩

private theorem edges (s : CPU) :
    observations low s = [[.fetch s.pc 4],[.fetch (s.pc + 4) 4]] ∧
    observations high s = [[.fetch s.pc 4],[.fetch (s.pc + 4) 4]] := by
  simp (config := {decide := true}) [low,high,observations,li,ins,lift,br,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance]

private theorem range_same (u w : CPU) (p : u.pc = base + 72#64) (q : w.pc = base + 72#64)
    (len : count u = count w) :
    rangeLog u = rangeLog w := by
  obtain ⟨pu,nu,_⟩ := low_effect u
  obtain ⟨pw,nw,_⟩ := low_effect w
  dsimp only [rangeLog]
  rw [(edges u).1,(edges w).1,(edges (execute low u)).2,(edges (execute low w)).2,
    pu,pw,len,p,q]

theorem paired (hs : Entry v base ptr s) (ht : Entry v base ptr t) :
    trace s = trace t ∧ (runChecks s).pc = (runChecks t).pc ∧
    (trace s).length ≤ 6 := by
  obtain ⟨ps,ns,_⟩ := first_effect hs
  obtain ⟨pt,nt,_⟩ := first_effect ht
  refine ⟨?_,(result hs).1.trans (result ht).1.symm,?_⟩
  · have firstEq := same_trace s t .receivedCells
      (hs.start.trans ht.start.symm) (hs.pointer.trans ht.pointer.symm)
    unfold trace
    rw [firstEq,ps,pt,hs.start,ht.start]
    by_cases same : v.cells.size = v.indices.length
    · rw [if_pos same] at ps pt ⊢
      rw [range_same _ _ ps pt (ns.trans nt.symm)]
    · rw [if_neg same,if_neg (by bv_omega),if_neg (by bv_omega)]
  · dsimp only [trace,rangeLog]
    split
    · split <;> first | exact (by decide : 6 ≤ 6) | exact (by decide : 4 ≤ 6)
    · exact (by decide : 2 ≤ 6)

#print axioms result
#print axioms paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Gate
