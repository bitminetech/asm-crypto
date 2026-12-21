import Proofs.KzgVerifyCellKzgProofBatch.ARMEntryPath
import Proofs.KzgVerifyCellKzgProofBatch.ARMIndexSerial

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages
open IndexCheck (Request data)
open IndexCheck.ARM64 (test resume route gate)
open CellRoutine.ARM64.Calls (entered)
open Crypto.Kzg.BatchImages.ARM64 (listCount)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem)

def scanned (v : Input) (u : State) := IndexCheck.ARM64.Entry.serial (.cell v) u

def resumed (v : Input) (u : State) := runDecoded (test (.cell v)) (scanned v u)

structure Retained (l : Layout) (v : Input) (s t : State) : Prop where
  stack : t.sp = (Entrance.stack s).body
  contents : l.Contents v t.mem
  outside : Layout.StackOnly (Entrance.stack s) s.mem t.mem
  live : t.status = .Running
  settings : t.readReg64 .x19 = l.settings
  keys : t.readReg64 .x20 = (l.commitments.payload 48 v.commitments.size).base
  indices : t.readReg64 .x21 = data l.indices (.cell v)
  cells : t.readReg64 .x22 = (l.cells.payload 2048 v.cells.size).base
  proofs : t.readReg64 .x23 = (l.proofs.payload 48 v.proofs.size).base
  work : t.readReg64 .x24 = l.work + 8
  result : t.readReg64 .x25 = l.result
  n : t.readReg64 .x26 = listCount s

def Branch (v : Input) (s t : State) :=
  (t.pc = s.pc + 172#64 ∧ Ready v) ∨
  (t.pc = s.pc + 1840#64 ∧ reference v = (16,none) ∧ t.readReg64 .x0 = 16)

variable {l : Layout} {v : Input} {s t : State}

abbrev Checker (l : Layout) (v : Input) (s t : State) :=
  IndexCheck.ARM64.Entry l.indices (.cell v) s.pc (stack s).body (child v s t)

theorem afterScan (p : Prepared l v s t) (e : Entry l v s) (live : s.status = .Running)
    (check : Checker l v s t) :
    let out := scanned v (child v s t)
    out.pc = resume (.cell v) s.pc ∧
    (Request.cell v).Result (out.readReg64 .x0) ∧ Retained l v s out := by
  let u := scanned v (child v s t)
  obtain ⟨_,mem,pc,rc,sp,ok,regs⟩ := check.native
  change u.mem = _ at mem
  have outside : Layout.StackOnly (stack s) s.mem u.mem := by
    rw [mem]
    change Layout.StackOnly _ _ t.mem
    rw [p.mem]
    exact saved e.space.room
  have stk : u.sp = (stack s).body := by
    exact sp.trans check.stack
  refine ⟨pc,rc,stk,e.space.transport e.data outside,outside,ok.trans (p.live.trans live),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (regs.regs 19#5 (by decide)).trans p.settings
  · exact (regs.regs 20#5 (by decide)).trans p.keys
  · exact (regs.regs 21#5 (by decide)).trans p.indices
  · exact (regs.regs 22#5 (by decide)).trans p.cells
  · exact (regs.regs 23#5 (by decide)).trans p.proofs
  · exact (regs.regs 24#5 (by decide)).trans p.work
  · exact (regs.regs 25#5 (by decide)).trans p.result
  · exact (regs.regs 26#5 (by decide)).trans p.n

theorem afterBranch {u : State} (kept : Retained l v s u)
    (pc : u.pc = resume (.cell v) s.pc) (rc : (Request.cell v).Result (u.readReg64 .x0)) :
    let w := runDecoded (test (.cell v)) u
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
    exact ⟨kept.stack,kept.contents,kept.outside,kept.live,kept.settings,kept.keys,kept.indices,
      kept.cells,kept.proofs,kept.work,kept.result,kept.n⟩

#print axioms afterScan
#print axioms afterBranch
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
