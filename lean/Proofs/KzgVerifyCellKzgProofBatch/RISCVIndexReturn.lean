import Proofs.KzgVerifyCellKzgProofBatch.RISCVEntryPath
import Proofs.KzgVerifyCellKzgProofBatch.RISCVIndexSerial

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages
open IndexCheck (Request data)
open IndexCheck.RISCV64 (test resume route gate)
open CellRoutine.RISCV64.Calls (entered)
open Crypto.Kzg.BatchImages.RISCV64 (listCount)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)

def scanned (v : Input) (u : CPU) := IndexCheck.RISCV64.Entry.serial (.cell v) u

def resumed (v : Input) (u : CPU) := execute (test (.cell v)) (scanned v u)

structure Retained (l : Layout) (v : Input) (s t : CPU) : Prop where
  stack : t.reg 2 = (Entrance.stack s).body
  contents : l.Contents v t.mem
  outside : Layout.StackOnly (Entrance.stack s) s.mem t.mem
  settings : t.reg 9 = l.settings
  keys : t.reg 18 = (l.commitments.payload 48 v.commitments.size).base
  indices : t.reg 19 = data l.indices (.cell v)
  cells : t.reg 20 = (l.cells.payload 2048 v.cells.size).base
  proofs : t.reg 21 = (l.proofs.payload 48 v.proofs.size).base
  work : t.reg 22 = l.work + 8
  result : t.reg 23 = l.result
  n : t.reg 24 = listCount s

def Branch (v : Input) (s t : CPU) :=
  (t.pc = s.pc + 126#64 ∧ Ready v) ∨
  (t.pc = s.pc + 1336#64 ∧ reference v = (16,none) ∧ t.reg 10 = 16)

variable {l : Layout} {v : Input} {s t : CPU}

abbrev Checker (l : Layout) (v : Input) (s t : CPU) :=
  IndexCheck.RISCV64.Entry l.indices (.cell v) s.pc (stack s).body (child v s t)

theorem afterScan (p : Prepared l v s t) (e : Entry l v s)
    (check : Checker l v s t) :
    let out := scanned v (child v s t)
    out.pc = resume (.cell v) s.pc ∧
    (Request.cell v).Result (out.reg 10) ∧ Retained l v s out := by
  let u := scanned v (child v s t)
  obtain ⟨_,mem,pc,rc,regs⟩ := check.native
  change u.mem = _ at mem
  have outside : Layout.StackOnly (stack s) s.mem u.mem := by
    rw [mem]
    simp only [child,entered,CPU.put,p.mem]
    exact saved e.space.room
  have stk : u.reg 2 = (stack s).body := by
    have z := regs 2 (by decide) (by decide) (by decide) (by decide)
    exact z.trans check.stack
  refine ⟨pc,rc,stk,e.space.transport e.data outside,outside,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have same : (child v s t).reg 9 = t.reg 9 := by
      simp [child,entered,CPU.reg,CPU.put]
    exact (regs 9 (by decide) (by decide) (by decide) (by decide)).trans
      (same.trans p.settings)
  · have same : (child v s t).reg 18 = t.reg 18 := by
      simp [child,entered,CPU.reg,CPU.put]
    exact (regs 18 (by decide) (by decide) (by decide) (by decide)).trans
      (same.trans p.keys)
  · have same : (child v s t).reg 19 = t.reg 19 := by
      simp [child,entered,CPU.reg,CPU.put]
    exact (regs 19 (by decide) (by decide) (by decide) (by decide)).trans
      (same.trans p.indices)
  · have same : (child v s t).reg 20 = t.reg 20 := by
      simp [child,entered,CPU.reg,CPU.put]
    exact (regs 20 (by decide) (by decide) (by decide) (by decide)).trans
      (same.trans p.cells)
  · have same : (child v s t).reg 21 = t.reg 21 := by
      simp [child,entered,CPU.reg,CPU.put]
    exact (regs 21 (by decide) (by decide) (by decide) (by decide)).trans
      (same.trans p.proofs)
  · have same : (child v s t).reg 22 = t.reg 22 := by
      simp [child,entered,CPU.reg,CPU.put]
    exact (regs 22 (by decide) (by decide) (by decide) (by decide)).trans
      (same.trans p.work)
  · have same : (child v s t).reg 23 = t.reg 23 := by
      simp [child,entered,CPU.reg,CPU.put]
    exact (regs 23 (by decide) (by decide) (by decide) (by decide)).trans
      (same.trans p.result)
  · have same : (child v s t).reg 24 = t.reg 24 := by
      simp [child,entered,CPU.reg,CPU.put]
    exact (regs 24 (by decide) (by decide) (by decide) (by decide)).trans
      (same.trans p.n)

theorem afterBranch {u : CPU} (kept : Retained l v s u)
    (pc : u.pc = resume (.cell v) s.pc) (rc : (Request.cell v).Result (u.reg 10)) :
    let w := execute (test (.cell v)) u
    Branch v s w ∧ Retained l v s w := by
  have choice := route pc rc
  dsimp only
  constructor
  · unfold Branch
    rw [gate]
    dsimp only at choice
    rw [gate] at choice
    exact choice
  · rw [gate]
    exact ⟨kept.stack,kept.contents,kept.outside,kept.settings,kept.keys,kept.indices,
      kept.cells,kept.proofs,kept.work,kept.result,kept.n⟩

#print axioms afterScan
#print axioms afterBranch
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks
