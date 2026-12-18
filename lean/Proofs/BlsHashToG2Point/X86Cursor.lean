import Proofs.BlsHashToG2Point.Footprint
import Proofs.BlsHashToG2Point.X86Service
import Proofs.BlsHashToG2Point.X86Arrival
import Proofs.BlsHashToG2Point.X86Continue
import Proofs.BlsHashToG2Point.X86Push

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open Crypto.Baseline
open X86
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (hasADX FeatureProfile)
variable [FeatureProfile]
open Crypto.X86_64 (platformState)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (stackRegion)

structure Cursor (l : Layout) (base top : BitVec 64) (a : Cpu) (i : Phase) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (position i)
  stack : s.regs.get .rsp = top
  work : s.regs.get .rbx = l.work.base
  point : s.regs.get .rbp = l.point
  live : s.ms = none
  platform : platformState s = platformState a
  frame : Footprint l top 2752 (byteView a.mem) (byteView s.mem) i
  data : i.Data l (byteView s.mem)
  failure : i = .failure → s.regs.get .rax = 10#64

structure AtEntry (l : Layout) (base top : BitVec 64) (a : Cpu) (i : Phase) (active : 0 < i.remaining) (s : Cpu) : Prop where
  pc : s.rip = (site i active).target hasADX base
  link : s.mem.readSize .q (s.regs.get .rsp) = base + BitVec.ofNat 64 ((site i active).offset + 5)
  stack : s.regs.get .rsp = (top - 8#64)
  work : s.regs.get .rbx = l.work.base
  point : s.regs.get .rbp = l.point
  live : s.ms = none
  platform : platformState s = platformState a
  frame : Footprint l top 2752 (byteView a.mem) (byteView s.mem) i
  data : i.Data l (byteView s.mem)
  operands : i.Operands l (s.regs.get .rdi) (s.regs.get .rsi) (s.regs.get .rdx)

structure AtReturn (l : Layout) (base top : BitVec 64) (a : Cpu) (i : Phase) (active : 0 < i.remaining) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 ((site i active).offset + 5)
  stack : s.regs.get .rsp = top
  work : s.regs.get .rbx = l.work.base
  point : s.regs.get .rbp = l.point
  live : s.ms = none
  platform : platformState s = platformState a
  frame : Footprint l top 2752 (byteView a.mem) (byteView s.mem) (i.advance l)
  data : (i.advance l).Data l (byteView s.mem)
  test : i.Branch l (s.regs.get .rax)

variable {l : Layout} {base top : BitVec 64} {auth : Authority} {a s t u v : Cpu} {i : Phase} {e f : List Event} {active : 0 < i.remaining}

theorem Cursor.entry (h : Cursor l base top a i s) (active : 0 < i.remaining)
    (room : Room l top 2752) (target : canonical ((site i active).target hasADX base) = true)
    (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e (entered hasADX (site i active) s)) :
    AtEntry l base top a i active (entered hasADX (site i active) s) := by
  have ps := h.pc
  rw [← site_position active] at ps
  have r := entered_effect (site i active) ps h.live target
  have same := r.advance room h.stack active h.frame h.data
  exact ⟨r.pc,r.link,by rw [r.stack,h.stack],r.work.trans h.work,r.point.trans h.point,
    r.live,run.keeps_platform.trans h.platform,same.1,same.2,entered_operands active r h.work h.point⟩

theorem AtEntry.finish (h : AtEntry l base top a i active s) (room : Room l top 2752)
    (served : Served l ((site i active).target hasADX base) auth i s e t) :
    AtReturn l base top a i active t := by
  have after := served.path.resumed
  have next := h.data.advance room.valid served.effect
  refine ⟨after.pc.trans h.link,?_,after.work.trans h.work,after.point.trans h.point,
    after.live,after.platform.trans h.platform,?_,next.2,next.1⟩
  · rw [after.sp,h.stack,BitVec.sub_add_cancel]
  · apply h.frame.advance active (byte_retained _ _)
    intro p work stack point
    have reduced : Room l (s.regs.get .rsp) 2744 := by
      rw [h.stack]; exact room.below (by decide : 8+2744 ≤ 2752)
    have below : ¬(stackRegion (s.regs.get .rsp) 2744).Contains p := by
      rw [h.stack]
      exact fun hit => stack (room.split_stack (by decide : 8+2744 ≤ 2752) p hit)
    have cell := served.path.frame reduced p work below point
    change some (none,t.mem.read p) = some (none,s.mem.read p)
    rw [cell]

theorem AtReturn.next (h : AtReturn l base top a i active s)
    (c : Continued hasADX base auth (position (i.advance l)) s f t) :
    Cursor l base top a (i.advance l) t := by
  have failed : i.advance l = .failure → t.regs.get .rax = 10#64 :=
    fun reject => c.status.trans (Phase.on_failure h.test active reject)
  refine ⟨c.pc,?_,?_,?_,c.live,?_ ,
    by rw [c.memory];exact h.frame,by rw [c.memory];exact h.data,failed⟩
  · rw [c.registers];exact h.stack
  · rw [c.registers];exact h.work
  · rw [c.registers];exact h.point
  · exact c.replay.keeps_platform.trans h.platform

#print axioms Cursor.entry
#print axioms AtEntry.finish
#print axioms AtReturn.next

end Crypto.BlsHashToG2Point.X86_64.Stages
