import Proofs.BlsHashToG2Point.Footprint
import Proofs.BlsHashToG2Point.ARMService
import Proofs.BlsHashToG2Point.ARMArrival
import Proofs.BlsHashToG2Point.ARMContinue

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (stackRegion)

structure Cursor (l : Layout) (base top : BitVec 64) (a : Arm64.State) (i : Phase) (s : Arm64.State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (position i)
  stack : s.sp = top
  work : s.readReg64 .x21 = l.work.base
  point : s.readReg64 .x22 = l.point
  live : s.status = .Running
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0
  frame : Footprint l top 2912 a.mem s.mem i
  data : i.Data l s.mem
  failure : i = .failure → s.readReg64 .x0 = 10#64

structure AtEntry (l : Layout) (base top : BitVec 64) (a : Arm64.State) (i : Phase) (active : 0 < i.remaining) (s : Arm64.State) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 (site i active).delta
  link : s.readReg64 .lr = base + BitVec.ofNat 64 ((site i active).offset + 4)
  stack : s.sp = top
  work : s.readReg64 .x21 = l.work.base
  point : s.readReg64 .x22 = l.point
  live : s.status = .Running
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0
  frame : Footprint l top 2912 a.mem s.mem i
  data : i.Data l s.mem
  operands : i.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)

structure AtReturn (l : Layout) (base top : BitVec 64) (a : Arm64.State) (i : Phase) (active : 0 < i.remaining) (s : Arm64.State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 ((site i active).offset + 4)
  stack : s.sp = top
  work : s.readReg64 .x21 = l.work.base
  point : s.readReg64 .x22 = l.point
  live : s.status = .Running
  platform : s.readReg64 .x18 = a.readReg64 .x18
  vectors : s.vregs = a.vregs
  fpsr : s.fpsr = a.fpsr
  threadPointer : s.tpidrEl0 = a.tpidrEl0
  frame : Footprint l top 2912 a.mem s.mem (i.advance l)
  data : (i.advance l).Data l s.mem
  test : i.Branch l (s.readReg64 .x0)

variable {l : Layout} {base top : BitVec 64} {a s t u v : Arm64.State} {i : Phase} {e f : List InstructionObservation} {active : 0 < i.remaining}

theorem Cursor.entry (h : Cursor l base top a i s) (active : 0 < i.remaining)
    : AtEntry l base top a i active (entered (site i active) s) := by
  have ps := h.pc
  rw [← site_position active] at ps
  have r := entered_effect (site i active) base s ps
  obtain ⟨g,v,f,p⟩ := entered_fixed (site i active) s
  exact ⟨r.pc,r.link,r.stack.trans h.stack,r.work.trans h.work,r.point.trans h.point,
    r.live.trans h.live,g.trans h.platform,v.trans h.vectors,f.trans h.fpsr,p.trans h.threadPointer,
    by rw [r.memory];exact h.frame,by rw [r.memory];exact h.data,entered_operands active r h.work h.point⟩

theorem AtEntry.finish (h : AtEntry l base top a i active s) (room : Room l top 2912)
    (served : Served l (base + BitVec.ofInt 64 (site i active).delta) i s e t) :
    AtReturn l base top a i active t := by
  have after := served.path.resumed
  have next := h.data.advance room.valid served.effect
  refine ⟨after.pc.trans h.link,?_,after.work.trans h.work,after.point.trans h.point,
    after.live,after.platform.trans h.platform,after.vectors.trans h.vectors,after.fpsr.trans h.fpsr,after.threadPointer.trans h.threadPointer,?_,next.2,next.1⟩
  · exact after.sp.trans h.stack
  · apply h.frame.advance active served.path.retained
    intro p work stack point
    exact served.path.frame (by rw [h.stack]; exact room) p work (by rw [h.stack]; exact stack) point

theorem AtReturn.next (h : AtReturn l base top a i active s)
    (c : Continued base (position (i.advance l)) s f t) :
    Cursor l base top a (i.advance l) t := by
  have failed : i.advance l = .failure → t.readReg64 .x0 = 10#64 :=
    fun reject => c.status.trans (Phase.on_failure h.test active reject)
  refine ⟨c.pc,?_,?_,?_,?_,?_ ,?_ ,?_ ,?_ ,
    by rw [c.memory];exact h.frame,by rw [c.memory];exact h.data,failed⟩
  · rw [c.pcOnly]; exact h.stack
  · rw [c.pcOnly]; exact h.work
  · rw [c.pcOnly]; exact h.point
  · rw [c.pcOnly]; exact h.live
  · rw [c.pcOnly]; exact h.platform
  · rw [c.pcOnly]; exact h.vectors
  · rw [c.pcOnly]; exact h.fpsr
  · rw [c.pcOnly]; exact h.threadPointer

#print axioms Cursor.entry
#print axioms AtEntry.finish
#print axioms AtReturn.next

end Crypto.BlsHashToG2Point.ARM64.Stages
