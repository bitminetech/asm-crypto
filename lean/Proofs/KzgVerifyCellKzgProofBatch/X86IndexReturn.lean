import Proofs.KzgVerifyCellKzgProofBatch.X86EntryPath
import Proofs.KzgVerifyCellKzgProofBatch.X86IndexSerial

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks

open Crypto.Kzg.BatchImages
open IndexCheck (Request data)
open IndexCheck.X86_64 (test resume route gate)
open CellRoutine.X86_64.Calls (entered)
open Crypto.Kzg.BatchImages.X86_64 (listCount)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)

def scanned (v : Input) (u : Cpu) := IndexCheck.X86_64.Entry.serial (.cell v) u

def resumed (v : Input) (u : Cpu) := execute (test (.cell v)) (scanned v u)

structure Retained (l : Layout) (v : Input) (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = (Entrance.stack s).body
  contents : l.Contents v (byteView t.mem)
  outside : Layout.StackOnly (Entrance.stack s) (byteView s.mem) (byteView t.mem)
  live : t.ms = none
  settings : t.regs.get .rbx = l.settings
  keys : t.regs.get .rbp = (l.commitments.payload 48 v.commitments.size).base
  indices : t.regs.get .r12 = data l.indices (.cell v)
  cells : t.regs.get .r13 = (l.cells.payload 2048 v.cells.size).base
  proofs : t.regs.get .r14 = (l.proofs.payload 48 v.proofs.size).base
  work : t.regs.get .r15 = l.work + 8
  n : t.mem.readSize .q ((Entrance.stack s).body + 112#64) = listCount s

def Branch (v : Input) (s t : Cpu) :=
  (t.rip = s.rip + 153#64 ∧ Ready v) ∨
  (t.rip = s.rip + 2327#64 ∧ reference v = (16,none) ∧ t.regs.get .rax = 16)

variable {l : Layout} {v : Input} {s t : Cpu}

abbrev Checker (l : Layout) (v : Input) (s t : Cpu) :=
  IndexCheck.X86_64.Entry l.indices (.cell v) s.rip (stack s).child (child v s t)

theorem afterScan (p : Prepared l v s t) (e : Entry l v s)
    (check : Checker l v s t) :
    let out := scanned v (child v s t)
    out.rip = resume (.cell v) s.rip ∧
    (Request.cell v).Result (out.regs.get .rax) ∧ Retained l v s out := by
  let u := scanned v (child v s t)
  obtain ⟨_,mem,pc,rc,sp,ok,_,regs⟩ := check.native
  change u.mem = _ at mem
  have outside : Layout.StackOnly (stack s) (byteView s.mem) (byteView u.mem) := by
    rw [mem]
    exact p.preserved e
  have stk : u.regs.get .rsp = (stack s).body := by
    exact sp.trans (by rw [check.stack]; exact BitVec.sub_add_cancel ..)
  refine ⟨pc,rc,stk,e.space.transport e.data outside,outside,ok,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (regs ⟨0,by decide⟩).trans p.settings
  · exact (regs ⟨1,by decide⟩).trans p.keys
  · exact (regs ⟨2,by decide⟩).trans p.indices
  · exact (regs ⟨3,by decide⟩).trans p.cells
  · exact (regs ⟨4,by decide⟩).trans p.proofs
  · exact (regs ⟨5,by decide⟩).trans p.work
  · change u.mem.readSize .q _ = _
    rw [mem,Crypto.X86_64.byteView_read64,p.memory]
    have original := countSlot s
    rw [Crypto.X86_64.byteView_read64] at original
    change ((byteView (BatchImages.X86_64.stackMemory .cell s)).write64 ((stack s).body - 8#64) _
      |>.read64 ((stack s).body + 112#64)) = _
    rw [BitVec.sub_eq_add_neg,VerifyBlobKzgProofBatch.StackSlots.other _ _ (-8#64) 112#64 _ (by decide +kernel)]
    exact original

theorem afterBranch {u : Cpu} (kept : Retained l v s u)
    (pc : u.rip = resume (.cell v) s.rip) (rc : (Request.cell v).Result (u.regs.get .rax))
    (jump : canonical (s.rip + 2327#64) = true) :
    let w := execute (test (.cell v)) u
    Branch v s w ∧ Retained l v s w := by
  have can : canonical (u.rip + Request.ifVerify (.cell v) 2183 1208) = true := by
    rw [pc]
    change canonical (s.rip + 144#64 + 2183#64) = true
    rw [BitVec.add_assoc]
    exact jump
  have choice := route pc rc kept.live can
  dsimp only
  constructor
  · unfold Branch
    rw [gate _ _ kept.live can]
    dsimp only at choice
    rw [gate _ _ kept.live can] at choice
    exact choice
  · rw [gate _ _ kept.live can]
    exact ⟨kept.stack,kept.contents,kept.outside,kept.live,kept.settings,kept.keys,kept.indices,
      kept.cells,kept.proofs,kept.work,kept.n⟩

#print axioms afterScan
#print axioms afterBranch
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Blocks
