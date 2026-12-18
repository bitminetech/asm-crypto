import Proofs.BlsHashToG2Point.Footprint
import Proofs.BlsHashToG2Point.RISCVService
import Proofs.BlsHashToG2Point.RISCVArrival
import Proofs.BlsHashToG2Point.RISCVContinue
import Proofs.BlsHashToG2Point.RISCVPhysical

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.HMACSHA256 (stackRegion)

structure Cursor (l : Layout) (base top : BitVec 64) (a : CPU) (i : Phase) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (position i)
  stack : s.reg 2 = top
  work : s.reg 19 = l.work.base
  point : s.reg 20 = l.point
  gp : s.reg 3 = a.reg 3
  tp : s.reg 4 = a.reg 4
  frame : Footprint l top 2976 a.mem s.mem i
  data : i.Data l s.mem
  failure : i = .failure → s.reg 10#5 = 10#64

structure AtEntry (l : Layout) (base top : BitVec 64) (a : CPU) (i : Phase) (active : 0 < i.remaining) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 (site i active).delta
  link : s.reg 1 = base + BitVec.ofNat 64 ((site i active).offset + 4)
  stack : s.reg 2 = top
  work : s.reg 19 = l.work.base
  point : s.reg 20 = l.point
  gp : s.reg 3 = a.reg 3
  tp : s.reg 4 = a.reg 4
  frame : Footprint l top 2976 a.mem s.mem i
  data : i.Data l s.mem
  operands : i.Operands l (s.reg 10) (s.reg 11) (s.reg 12)

structure AtReturn (l : Layout) (base top : BitVec 64) (a : CPU) (i : Phase) (active : 0 < i.remaining) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 ((site i active).offset + 4)
  stack : s.reg 2 = top
  work : s.reg 19 = l.work.base
  point : s.reg 20 = l.point
  gp : s.reg 3 = a.reg 3
  tp : s.reg 4 = a.reg 4
  frame : Footprint l top 2976 a.mem s.mem (i.advance l)
  data : (i.advance l).Data l s.mem
  test : i.Branch l (s.reg 10#5)

variable {l : Layout} {base top : BitVec 64} {sc : BorrowScope} {a s t u v : CPU} {i : Phase} {e f : List (List Access)} {active : 0 < i.remaining}

theorem Cursor.entry (h : Cursor l base top a i s) (active : 0 < i.remaining)
    : AtEntry l base top a i active (entered (site i active) base s) := by
  have r := entered_effect (site i active) base s
  exact ⟨r.pc,r.link,r.stack.trans h.stack,r.work.trans h.work,r.point.trans h.point,
    r.gp.trans h.gp,r.tp.trans h.tp,
    by rw [r.memory];exact h.frame,by rw [r.memory];exact h.data,entered_operands active r h.work h.point⟩

theorem AtEntry.finish (h : AtEntry l base top a i active s) (room : Room l top 2976)
    (served : Served l (base + BitVec.ofInt 64 (site i active).delta) sc i s e t) :
    AtReturn l base top a i active t := by
  have after := served.path.resumed
  have next := h.data.advance room.valid served.effect
  refine ⟨after.pc.trans h.link,?_,after.work.trans h.work,after.point.trans h.point,
    after.gp.trans h.gp,after.tp.trans h.tp,?_,next.2,next.1⟩
  · exact after.sp.trans h.stack
  · apply h.frame.advance active served.path.retained
    intro p work stack point
    exact served.path.frame (by rw [h.stack]; exact room) p work (by rw [h.stack]; exact stack) point

theorem AtReturn.next (h : AtReturn l base top a i active s)
    (c : Continued base (position (i.advance l)) s f t) :
    Cursor l base top a (i.advance l) t := by
  have failed : i.advance l = .failure → t.reg 10#5 = 10#64 :=
    fun reject => c.status.trans (Phase.on_failure h.test active reject)
  refine ⟨c.pc,?_,?_,?_,?_ ,?_ ,
    by rw [c.memory];exact h.frame,by rw [c.memory];exact h.data,failed⟩
  · exact (c.registers _).trans h.stack
  · exact (c.registers _).trans h.work
  · exact (c.registers _).trans h.point
  · exact (c.registers _).trans h.gp
  · exact (c.registers _).trans h.tp

#print axioms Cursor.entry
#print axioms AtEntry.finish
#print axioms AtReturn.next

end Crypto.BlsHashToG2Point.RISCV64.Stages
