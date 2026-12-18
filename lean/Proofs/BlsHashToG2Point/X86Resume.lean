import Proofs.BlsHashToG2Point.X86Stages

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
open Crypto.HMACSHA256 (stackRegion)

open Crypto.X86_64 (platformState)
attribute [local instance] isoProfile

structure Resumed (s t : Cpu) : Prop where
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  sp : t.regs.get .rsp = s.regs.get .rsp + 8#64
  work : t.regs.get .rbx = s.regs.get .rbx
  point : t.regs.get .rbp = s.regs.get .rbp
  live : t.ms = none
  platform : platformState t = platformState s

variable {l : Layout} {base : BitVec 64} {auth : Authority} {s t : Cpu} {e : List Event}

theorem Route.resumed (path : Route l base auth s e t) : Resumed s t := by
  cases path with
  | convert _ r =>
    have a := r.result
    exact ⟨a.pc,a.stack,a.saved 0,a.saved 1,a.live,a.platform⟩
  | map _ r =>
    have a := r.abi
    exact ⟨a.returned,a.stack,a.saved 0,a.saved 1,a.live,r.platform⟩
  | iso _ r =>
    have a := r.serial
    exact ⟨a.returns,a.stack,a.saved 0,a.saved 1,a.live,a.platform⟩
  | add _ r =>
    have a := r.val.caller
    exact ⟨a.pc,a.stack,a.saved 0,a.saved 1,a.live,r.path.platform⟩

theorem Route.frame (room : Room l (s.regs.get .rsp) 2744) (path : Route l base auth s e t) (p : BitVec 64)
    (work : ¬l.work.Contains p) (stack : ¬(stackRegion (s.regs.get .rsp) 2744).Contains p) :
    (byteView t.mem).cells p = (byteView s.mem).cells p := by
  have away (v : l.Valid) (b : Block) : ¬(l.area b).Contains p :=
    fun hit => work (v.inside b p hit)
  cases path with
  | convert h r =>
    have stk (hit : (stackRegion (s.regs.get .rsp) 264).Contains p) : False :=
      stack ((show Room l (s.regs.get .rsp) 2744 from room).sub (by decide : 264 ≤ 2744) hit)
    apply r.frame
    change ¬ ((BlsFpFromBytes64.X86_64.output s).Contains p ∨ (BlsFpFromBytes64.X86_64.stack s).Contains p)
    rw [h.dst]
    exact fun a => a.elim (away h.room.valid _) stk
  | map h r =>
    have stk (hit : (stackRegion (s.regs.get .rsp) 2360).Contains p) : False :=
      stack ((show Room l (s.regs.get .rsp) 2744 from room).sub (by decide : 2360 ≤ 2744) hit)
    have eq : t.mem.read p = s.mem.read p := r.abi.frame p stk (by rw [h.output_eq]; exact away h.room.valid _)
    change some (none,t.mem.read p) = some (none,s.mem.read p)
    rw [eq]
  | iso h r =>
    have stk (hit : (stackRegion (s.regs.get .rsp) 1704).Contains p) : False :=
      stack ((show Room l (s.regs.get .rsp) 2744 from room).sub (by decide : 1704 ≤ 2744) hit)
    have eq : t.mem.read p = s.mem.read p := r.serial.frame p stk (by change ¬(BlsIsoMapG2.X86_64.outputArea s).Contains p; rw [h.output_eq]; exact away h.room.valid _)
    change some (none,t.mem.read p) = some (none,s.mem.read p)
    rw [eq]
  | add h r =>
    have stk (hit : (stackRegion (s.regs.get .rsp) 1976).Contains p) : False :=
      stack ((show Room l (s.regs.get .rsp) 2744 from room).sub (by decide : 1976 ≤ 2744) hit)
    have eq : t.mem.read p = s.mem.read p := r.val.outside p stk (by change ¬(BlsG2Double.pointRegion (BlsG2Add.X86_64.layout s).destination).Contains p; rw [h.output]; exact away h.room.valid .sum)
    change some (none,t.mem.read p) = some (none,s.mem.read p)
    rw [eq]

#print axioms Route.resumed
#print axioms Route.frame

end Crypto.BlsHashToG2Point.X86_64.Stages
