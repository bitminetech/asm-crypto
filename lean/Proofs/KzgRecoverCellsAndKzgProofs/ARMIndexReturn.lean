import Proofs.KzgRecoverCellsAndKzgProofs.ARMChild
import Proofs.KzgVerifyCellKzgProofBatch.ARMIndexSerial

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages
open IndexCheck (Request data)
open IndexCheck.ARM64 (test resume route gate)
open CellRoutine.ARM64.Calls (entered)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem)

def scanned (v : Input) (u : State) := IndexCheck.ARM64.Entry.serial (.recover v) u

def resumed (v : Input) (u : State) := runDecoded (test (.recover v)) (scanned v u)

structure Retained (l : Layout) (v : Input) (s t : State) : Prop where
  stack : t.sp = (Entrance.stack s).body
  contents : l.Contents v t.mem
  outside : Layout.StackOnly (Entrance.stack s) s.mem t.mem
  live : t.status = .Running
  settings : t.readReg64 .x19 = l.settings
  indices : t.readReg64 .x20 = data l.indices (.recover v)
  cells : t.readReg64 .x21 = (l.cells.payload 2048 v.cells.size).base
  work : t.readReg64 .x22 = l.work + 8
  result : t.readReg64 .x23 = l.result
  proofs : t.readReg64 .x24 = l.proofs
  n : (t.readReg64 .x25).toNat = v.indices.length

def Branch (v : Input) (s t : State) :=
  (t.pc = s.pc + 140#64 ∧ (Request.recover v).Continue) ∨
  (t.pc = s.pc + 1076#64 ∧ reference v = (16,none) ∧ t.readReg64 .x0 = 16)

variable {l : Layout} {v : Input} {s t : State}

abbrev Checker (l : Layout) (v : Input) (s t : State) :=
  IndexCheck.ARM64.Entry l.indices (.recover v) s.pc (stack s).body (child v s t)

theorem afterScan (p : Prepared l v s t) (e : Entry l v s)
    (check : Checker l v s t) :
    let out := scanned v (child v s t)
    out.pc = resume (.recover v) s.pc ∧
    (Request.recover v).Result (out.readReg64 .x0) ∧ Retained l v s out := by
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
  refine ⟨pc,rc,stk,e.space.transport e.data outside,outside,ok.trans p.live,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (regs.regs 19#5 (by decide)).trans p.settings
  · exact (regs.regs 20#5 (by decide)).trans p.indices
  · exact (regs.regs 21#5 (by decide)).trans p.cells
  · exact (regs.regs 22#5 (by decide)).trans p.work
  · exact (regs.regs 23#5 (by decide)).trans p.result
  · exact (regs.regs 24#5 (by decide)).trans p.proofs
  · exact (congrArg BitVec.toNat (regs.regs 25#5 (by decide))).trans p.n

theorem afterBranch {u : State} (kept : Retained l v s u)
    (pc : u.pc = resume (.recover v) s.pc) (rc : (Request.recover v).Result (u.readReg64 .x0)) :
    let w := runDecoded (test (.recover v)) u
    Branch v s w ∧ Retained l v s w := by
  have choice := IndexCheck.ARM64.route pc rc
  dsimp only
  constructor
  · unfold Branch
    rw [gate]
    dsimp only at choice
    rw [gate] at choice
    exact choice
  · rw [gate]
    exact ⟨kept.stack,kept.contents,kept.outside,kept.live,kept.settings,kept.indices,
      kept.cells,kept.work,kept.result,kept.proofs,kept.n⟩

#print axioms afterScan
#print axioms afterBranch
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
