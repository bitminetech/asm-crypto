import Proofs.BlsHashToG2.X86AffineEnter

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open X86
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsXmd.X86_64 (rd)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child l.dst}
  {base : Address} {a b s t : Cpu} {fast : Bool}


open Crypto.BlsXmd.X86_64 (record)
variable {ra rb : Authority}

open Crypto.BlsHashToG2Point (savedAt)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsHashToG2Point.X86_64.Stages (byte_retained)
variable [FeatureProfile]
local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨hasADX⟩

open Crypto.BlsXmd.ARM64 (Same)
variable {count off : Nat} {site : CallSite} {u : Cpu}

structure Writing (l : Layout) (base : Address) (a : Cpu) (count off : Nat)
    (s : Cpu) : Prop where
  exit : Exit a s
  packed : Packing l (a.regs.get .rsp) 3064 248 count (byteView a.mem) (byteView s.mem)
  pc : s.rip = base + BitVec.ofNat 64 off
  output : s.regs.get .r13 = l.output

omit [FeatureProfile] in
theorem packing_view (h : Packing l (a.regs.get .rsp) 3064 248 count (byteView a.mem) (byteView s.mem)) :
    View l a s := ⟨h.access,h.frame⟩

omit [FeatureProfile] in
theorem Writing.view (h : Writing l base a count off s) : View l a s :=
  packing_view h.packed

open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256 (frame_base_end)

theorem Exit.back (x : Exit a s) (p : Entry l msg dst base hasADX ra a)
    (e : Entered hasADX base site s u)
    (live : t.ms = none) (stack : t.regs.get .rsp = u.regs.get .rsp + 8#64)
    (v : View l a t) (same : Same (byteView u.mem) (byteView t.mem) (stackRegion (a.regs.get .rsp) 48)) :
    Exit a t := by
  have link : Same (byteView a.mem) (byteView t.mem) (linkSlot a) :=
    fun q hit => v.fixed q (fun z => p.link.scratch q ⟨p.inputs.room.valid.inside q z,hit⟩)
      (fun z => p.link.output q ⟨z,hit⟩) (fun z => p.link.stack q ⟨z,hit⟩)
  have keep := push_keep e p.inputs.room x.stack
  refine ⟨x.valid,?_,x.saved.trans ((keep.sub ?_).trans same),live,?_,x.target⟩
  · rw [stack,e.stack,x.stack];bv_omega
  · exact fun _ hit => (p.inputs.room.narrow (by decide : 248 ≤ 3064)).sub (by decide) hit
  · rw [byteView_read64,byteView_read64]
    simpa [linkSlot,BlsXmd.ARM64.addr] using link.word p.link.valid 0 (by change 0+8 ≤ 8;decide)

theorem Writing.push (w : Writing l base a count off s) (room : Space l (a.regs.get .rsp) 3064)
    (e : Entered hasADX base site s u) :
    Packing l (a.regs.get .rsp) 3064 248 count (byteView a.mem) (byteView u.mem) := by
  apply w.packed.stable (saved := 48) (gap := 8) (child := 0)
    ⟨room,w.packed.fits,by decide,by decide⟩ (byte_retained _ _) (push_keep e room w.exit.stack)
  · intro j _ r hit
    exact push_frame e room w.exit.stack r
      (fun k => room.output r ⟨k,chunk_inside room.valid.output j r hit⟩)
  · exact fun r _ st => push_frame e room w.exit.stack r st

#print axioms packing_view
#print axioms Writing.view
#print axioms Exit.back
#print axioms Writing.push

end Crypto.BlsHashToG2.X86_64.Stages
